import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.ReduceModChar

/- @donor: lucas-prime-factor-list-certificate | Certifies primality from a list of prime factors of p-1 and modular powers. -/
namespace PrimeFactorCertificate

private theorem prime_dvd_prod_mem {q : ℕ} (hq : Nat.Prime q) (ps : List ℕ)
    (hps : ∀ p ∈ ps, Nat.Prime p) (hd : q ∣ ps.prod) : q ∈ ps := by
  induction ps with
  | nil =>
    have hone : q ∣ 1 := by simpa only [List.prod_nil] using hd
    exact (hq.ne_one (Nat.dvd_one.mp hone)).elim
  | cons p ps ih =>
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with hp | htail
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (hps p List.mem_cons_self)).mp hp
      exact List.mem_cons.mpr (Or.inl heq)
    · exact List.mem_cons_of_mem p (ih (fun a ha => hps a (List.mem_cons_of_mem p ha)) htail)

/-- Apply Lucas primality without evaluating Mathlib's factorization of p-1. -/
theorem certify (p b : ℕ) (ps : List ℕ) (hprod : ps.prod = p - 1)
    (hprimes : ∀ q ∈ ps, Nat.Prime q) (hpow : (b : ZMod p) ^ (p - 1) = 1)
    (hproper : ∀ q ∈ ps, (b : ZMod p) ^ ((p - 1) / q) ≠ 1) : Nat.Prime p := by
  apply lucas_primality p (b : ZMod p) hpow
  intro q hq hd
  apply hproper q (prime_dvd_prod_mem hq ps hprimes ?_)
  exact hprod.symm ▸ hd

example : Nat.Prime 17 := by
  refine certify 17 3 [2, 2, 2, 2] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hq
    exact hq.symm ▸ Nat.prime_two
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hq
    subst q
    decide

end PrimeFactorCertificate
/- @end_donor -/

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under gr/b28-green-tao-k27-witness/ (exclude .lake/) -/


namespace SharpBounds

/-- Certified length `k ≥ C` of a non-constant arithmetic progression consisting entirely of primes
    (`199 + 210·j` for `0 ≤ j < 10` certifies `C = 10`; Frind–Job–Paulhus reaches `k = 27`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ (a d k : ℕ), 1 ≤ d ∧ C ≤ (k : ℝ) ∧ ∀ j < k, Nat.Prime (a + j * d)

private theorem isPrime2 : Nat.Prime 2 := by norm_num

private theorem isPrime5 : Nat.Prime 5 := by norm_num

private theorem isPrime11 : Nat.Prime 11 := by norm_num

private theorem isPrime29 : Nat.Prime 29 := by norm_num

private theorem isPrime2371 : Nat.Prime 2371 := by norm_num

private theorem isPrime3 : Nat.Prime 3 := by norm_num

private theorem isPrime5569 : Nat.Prime 5569 := by norm_num

private theorem isPrime5107 : Nat.Prime 5107 := by norm_num

private theorem isPrime30643 : Nat.Prime 30643 := by
  refine PrimeFactorCertificate.certify 30643 2 [2, 3, 5107] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime5107
  · change (2 : ZMod 30643) ^ 30642 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · change (2 : ZMod 30643) ^ 15321 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 30643) ^ 10214 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 30643) ^ 6 ≠ 1
      reduce_mod_char; decide

private theorem isPrime29693250859 : Nat.Prime 29693250859 := by
  refine PrimeFactorCertificate.certify 29693250859 2 [2, 3, 29, 5569, 30643] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime29
    · exact isPrime5569
    · exact isPrime30643
  · change (2 : ZMod 29693250859) ^ 29693250858 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 29693250859) ^ 14846625429 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 29693250859) ^ 9897750286 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 29693250859) ^ 1023905202 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 29693250859) ^ 5331882 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 29693250859) ^ 969006 ≠ 1
      reduce_mod_char; decide

private theorem isPrime224584605939537911 : Nat.Prime 224584605939537911 := by
  refine PrimeFactorCertificate.certify 224584605939537911 7 [2, 5, 11, 29, 2371, 29693250859] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime5
    · exact isPrime11
    · exact isPrime29
    · exact isPrime2371
    · exact isPrime29693250859
  · change (7 : ZMod 224584605939537911) ^ 224584605939537910 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · change (7 : ZMod 224584605939537911) ^ 112292302969768955 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 224584605939537911) ^ 44916921187907582 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 224584605939537911) ^ 20416782358139810 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 224584605939537911) ^ 7744296756535790 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 224584605939537911) ^ 94721470240210 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 224584605939537911) ^ 7563490 ≠ 1
      reduce_mod_char; decide

private theorem isPrime59 : Nat.Prime 59 := by norm_num

private theorem isPrime89 : Nat.Prime 89 := by norm_num

private theorem isPrime73 : Nat.Prime 73 := by norm_num

private theorem isPrime463 : Nat.Prime 463 := by norm_num

private theorem isPrime439 : Nat.Prime 439 := by norm_num

private theorem isPrime51803 : Nat.Prime 51803 := by
  refine PrimeFactorCertificate.certify 51803 2 [2, 59, 439] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime59
    · exact isPrime439
  · change (2 : ZMod 51803) ^ 51802 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · change (2 : ZMod 51803) ^ 25901 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 51803) ^ 878 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 51803) ^ 118 ≠ 1
      reduce_mod_char; decide

private theorem isPrime310819 : Nat.Prime 310819 := by
  refine PrimeFactorCertificate.certify 310819 2 [2, 3, 51803] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime51803
  · change (2 : ZMod 310819) ^ 310818 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · change (2 : ZMod 310819) ^ 155409 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 310819) ^ 103606 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 310819) ^ 6 ≠ 1
      reduce_mod_char; decide

private theorem isPrime105053713811 : Nat.Prime 105053713811 := by
  refine PrimeFactorCertificate.certify 105053713811 2 [2, 5, 73, 463, 310819] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime5
    · exact isPrime73
    · exact isPrime463
    · exact isPrime310819
  · change (2 : ZMod 105053713811) ^ 105053713810 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 105053713811) ^ 52526856905 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 105053713811) ^ 21010742762 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 105053713811) ^ 1439091970 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 105053713811) ^ 226897870 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 105053713811) ^ 337990 ≠ 1
      reduce_mod_char; decide

private theorem isPrime242720302537486841 : Nat.Prime 242720302537486841 := by
  refine PrimeFactorCertificate.certify 242720302537486841 3 [2, 2, 2, 5, 11, 59, 89, 105053713811] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime2
    · exact isPrime2
    · exact isPrime5
    · exact isPrime11
    · exact isPrime59
    · exact isPrime89
    · exact isPrime105053713811
  · change (3 : ZMod 242720302537486841) ^ 242720302537486840 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 242720302537486841) ^ 121360151268743420 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 242720302537486841) ^ 121360151268743420 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 242720302537486841) ^ 121360151268743420 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 242720302537486841) ^ 48544060507497368 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 242720302537486841) ^ 22065482048862440 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 242720302537486841) ^ 4113903432838760 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 242720302537486841) ^ 2727194410533560 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 242720302537486841) ^ 2310440 ≠ 1
      reduce_mod_char; decide

private theorem isPrime4793 : Nat.Prime 4793 := by norm_num

private theorem isPrime6701 : Nat.Prime 6701 := by norm_num

private theorem isPrime19 : Nat.Prime 19 := by norm_num

private theorem isPrime67 : Nat.Prime 67 := by norm_num

private theorem isPrime97151 : Nat.Prime 97151 := by
  refine PrimeFactorCertificate.certify 97151 13 [2, 5, 5, 29, 67] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime5
    · exact isPrime5
    · exact isPrime29
    · exact isPrime67
  · change (13 : ZMod 97151) ^ 97150 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · change (13 : ZMod 97151) ^ 48575 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 97151) ^ 19430 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 97151) ^ 19430 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 97151) ^ 3350 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 97151) ^ 1450 ≠ 1
      reduce_mod_char; decide

private theorem isPrime1943021 : Nat.Prime 1943021 := by
  refine PrimeFactorCertificate.certify 1943021 2 [2, 2, 5, 97151] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime2
    · exact isPrime5
    · exact isPrime97151
  · change (2 : ZMod 1943021) ^ 1943020 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · change (2 : ZMod 1943021) ^ 971510 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1943021) ^ 971510 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1943021) ^ 388604 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1943021) ^ 20 ≠ 1
      reduce_mod_char; decide

private theorem isPrime73834799 : Nat.Prime 73834799 := by
  refine PrimeFactorCertificate.certify 73834799 11 [2, 19, 1943021] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime19
    · exact isPrime1943021
  · change (11 : ZMod 73834799) ^ 73834798 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · change (11 : ZMod 73834799) ^ 36917399 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 73834799) ^ 3886042 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 73834799) ^ 38 ≠ 1
      reduce_mod_char; decide

private theorem isPrime260855999135435771 : Nat.Prime 260855999135435771 := by
  refine PrimeFactorCertificate.certify 260855999135435771 2 [2, 5, 11, 4793, 6701, 73834799] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime5
    · exact isPrime11
    · exact isPrime4793
    · exact isPrime6701
    · exact isPrime73834799
  · change (2 : ZMod 260855999135435771) ^ 260855999135435770 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 260855999135435771) ^ 130427999567717885 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 260855999135435771) ^ 52171199827087154 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 260855999135435771) ^ 23714181739585070 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 260855999135435771) ^ 54424368690890 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 260855999135435771) ^ 38927921076770 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 260855999135435771) ^ 3532968230 ≠ 1
      reduce_mod_char; decide

private theorem isPrime7 : Nat.Prime 7 := by norm_num

private theorem isPrime127 : Nat.Prime 127 := by norm_num

private theorem isPrime19559 : Nat.Prime 19559 := by
  refine PrimeFactorCertificate.certify 19559 13 [2, 7, 11, 127] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime7
    · exact isPrime11
    · exact isPrime127
  · change (13 : ZMod 19559) ^ 19558 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · change (13 : ZMod 19559) ^ 9779 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 19559) ^ 2794 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 19559) ^ 1778 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 19559) ^ 154 ≠ 1
      reduce_mod_char; decide

private theorem isPrime39119 : Nat.Prime 39119 := by
  refine PrimeFactorCertificate.certify 39119 11 [2, 19559] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact isPrime2
    · exact isPrime19559
  · change (11 : ZMod 39119) ^ 39118 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · change (11 : ZMod 39119) ^ 19559 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 39119) ^ 2 ≠ 1
      reduce_mod_char; decide

private theorem isPrime6483519883 : Nat.Prime 6483519883 := by
  refine PrimeFactorCertificate.certify 6483519883 2 [2, 3, 3, 3, 7, 89, 439, 439] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime3
    · exact isPrime3
    · exact isPrime7
    · exact isPrime89
    · exact isPrime439
    · exact isPrime439
  · change (2 : ZMod 6483519883) ^ 6483519882 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 6483519883) ^ 3241759941 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 6483519883) ^ 2161173294 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 6483519883) ^ 2161173294 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 6483519883) ^ 2161173294 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 6483519883) ^ 926217126 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 6483519883) ^ 72848538 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 6483519883) ^ 14768838 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 6483519883) ^ 14768838 ≠ 1
      reduce_mod_char; decide

private theorem isPrime278991695733384701 : Nat.Prime 278991695733384701 := by
  refine PrimeFactorCertificate.certify 278991695733384701 2 [2, 2, 5, 5, 11, 39119, 6483519883] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime2
    · exact isPrime5
    · exact isPrime5
    · exact isPrime11
    · exact isPrime39119
    · exact isPrime6483519883
  · change (2 : ZMod 278991695733384701) ^ 278991695733384700 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 278991695733384701) ^ 139495847866692350 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 278991695733384701) ^ 139495847866692350 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 278991695733384701) ^ 55798339146676940 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 278991695733384701) ^ 55798339146676940 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 278991695733384701) ^ 25362881430307700 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 278991695733384701) ^ 7131871871300 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 278991695733384701) ^ 43030900 ≠ 1
      reduce_mod_char; decide

private theorem isPrime7481 : Nat.Prime 7481 := by norm_num

private theorem isPrime389 : Nat.Prime 389 := by norm_num

private theorem isPrime2243 : Nat.Prime 2243 := by norm_num

private theorem isPrime1492021171 : Nat.Prime 1492021171 := by
  refine PrimeFactorCertificate.certify 1492021171 11 [2, 3, 3, 5, 19, 389, 2243] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime3
    · exact isPrime5
    · exact isPrime19
    · exact isPrime389
    · exact isPrime2243
  · change (11 : ZMod 1492021171) ^ 1492021170 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (11 : ZMod 1492021171) ^ 746010585 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 1492021171) ^ 497340390 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 1492021171) ^ 497340390 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 1492021171) ^ 298404234 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 1492021171) ^ 78527430 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 1492021171) ^ 3835530 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 1492021171) ^ 665190 ≠ 1
      reduce_mod_char; decide

private theorem isPrime32824465763 : Nat.Prime 32824465763 := by
  refine PrimeFactorCertificate.certify 32824465763 2 [2, 11, 1492021171] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime11
    · exact isPrime1492021171
  · change (2 : ZMod 32824465763) ^ 32824465762 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · change (2 : ZMod 32824465763) ^ 16412232881 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 32824465763) ^ 2984042342 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 32824465763) ^ 22 ≠ 1
      reduce_mod_char; decide

private theorem isPrime297127392331333631 : Nat.Prime 297127392331333631 := by
  refine PrimeFactorCertificate.certify 297127392331333631 7 [2, 5, 11, 11, 7481, 32824465763] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime5
    · exact isPrime11
    · exact isPrime11
    · exact isPrime7481
    · exact isPrime32824465763
  · change (7 : ZMod 297127392331333631) ^ 297127392331333630 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · change (7 : ZMod 297127392331333631) ^ 148563696165666815 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 297127392331333631) ^ 59425478466266726 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 297127392331333631) ^ 27011581121030330 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 297127392331333631) ^ 27011581121030330 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 297127392331333631) ^ 39717603573230 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 297127392331333631) ^ 9052010 ≠ 1
      reduce_mod_char; decide

private theorem isPrime13 : Nat.Prime 13 := by norm_num

private theorem isPrime9127 : Nat.Prime 9127 := by
  refine PrimeFactorCertificate.certify 9127 3 [2, 3, 3, 3, 13, 13] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime3
    · exact isPrime3
    · exact isPrime13
    · exact isPrime13
  · change (3 : ZMod 9127) ^ 9126 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 9127) ^ 4563 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 9127) ^ 3042 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 9127) ^ 3042 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 9127) ^ 3042 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 9127) ^ 702 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 9127) ^ 702 ≠ 1
      reduce_mod_char; decide

private theorem isPrime17 : Nat.Prime 17 := by norm_num

private theorem isPrime109 : Nat.Prime 109 := by norm_num

private theorem isPrime4597 : Nat.Prime 4597 := by norm_num

private theorem isPrime51109447 : Nat.Prime 51109447 := by
  refine PrimeFactorCertificate.certify 51109447 5 [2, 3, 17, 109, 4597] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime17
    · exact isPrime109
    · exact isPrime4597
  · change (5 : ZMod 51109447) ^ 51109446 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · change (5 : ZMod 51109447) ^ 25554723 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 51109447) ^ 17036482 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 51109447) ^ 3006438 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 51109447) ^ 468894 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 51109447) ^ 11118 ≠ 1
      reduce_mod_char; decide

private theorem isPrime306656683 : Nat.Prime 306656683 := by
  refine PrimeFactorCertificate.certify 306656683 5 [2, 3, 51109447] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime51109447
  · change (5 : ZMod 306656683) ^ 306656682 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · change (5 : ZMod 306656683) ^ 153328341 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 306656683) ^ 102218894 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 306656683) ^ 6 ≠ 1
      reduce_mod_char; decide

private theorem isPrime1226626733 : Nat.Prime 1226626733 := by
  refine PrimeFactorCertificate.certify 1226626733 2 [2, 2, 306656683] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime2
    · exact isPrime306656683
  · change (2 : ZMod 1226626733) ^ 1226626732 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · change (2 : ZMod 1226626733) ^ 613313366 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1226626733) ^ 613313366 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1226626733) ^ 4 ≠ 1
      reduce_mod_char; decide

private theorem isPrime315263088929282561 : Nat.Prime 315263088929282561 := by
  refine PrimeFactorCertificate.certify 315263088929282561 6 [2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 11, 9127, 1226626733] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime2
    · exact isPrime2
    · exact isPrime2
    · exact isPrime2
    · exact isPrime2
    · exact isPrime2
    · exact isPrime2
    · exact isPrime2
    · exact isPrime5
    · exact isPrime11
    · exact isPrime9127
    · exact isPrime1226626733
  · change (6 : ZMod 315263088929282561) ^ 315263088929282560 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (6 : ZMod 315263088929282561) ^ 157631544464641280 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 315263088929282561) ^ 157631544464641280 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 315263088929282561) ^ 157631544464641280 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 315263088929282561) ^ 157631544464641280 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 315263088929282561) ^ 157631544464641280 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 315263088929282561) ^ 157631544464641280 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 315263088929282561) ^ 157631544464641280 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 315263088929282561) ^ 157631544464641280 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 315263088929282561) ^ 157631544464641280 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 315263088929282561) ^ 63052617785856512 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 315263088929282561) ^ 28660280811752960 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 315263088929282561) ^ 34541808801280 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 315263088929282561) ^ 257016320 ≠ 1
      reduce_mod_char; decide

private theorem isPrime2069 : Nat.Prime 2069 := by norm_num

private theorem isPrime37243 : Nat.Prime 37243 := by
  refine PrimeFactorCertificate.certify 37243 2 [2, 3, 3, 2069] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime3
    · exact isPrime2069
  · change (2 : ZMod 37243) ^ 37242 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · change (2 : ZMod 37243) ^ 18621 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 37243) ^ 12414 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 37243) ^ 12414 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 37243) ^ 18 ≠ 1
      reduce_mod_char; decide

private theorem isPrime337 : Nat.Prime 337 := by norm_num

private theorem isPrime251 : Nat.Prime 251 := by norm_num

private theorem isPrime422183 : Nat.Prime 422183 := by
  refine PrimeFactorCertificate.certify 422183 5 [2, 29, 29, 251] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime29
    · exact isPrime29
    · exact isPrime251
  · change (5 : ZMod 422183) ^ 422182 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · change (5 : ZMod 422183) ^ 211091 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 422183) ^ 14558 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 422183) ^ 14558 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 422183) ^ 1682 ≠ 1
      reduce_mod_char; decide

private theorem isPrime81381683813 : Nat.Prime 81381683813 := by
  refine PrimeFactorCertificate.certify 81381683813 3 [2, 2, 11, 13, 337, 422183] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime2
    · exact isPrime11
    · exact isPrime13
    · exact isPrime337
    · exact isPrime422183
  · change (3 : ZMod 81381683813) ^ 81381683812 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 81381683813) ^ 40690841906 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 81381683813) ^ 40690841906 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 81381683813) ^ 7398334892 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 81381683813) ^ 6260129524 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 81381683813) ^ 241488676 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 81381683813) ^ 192764 ≠ 1
      reduce_mod_char; decide

private theorem isPrime333398785527231491 : Nat.Prime 333398785527231491 := by
  refine PrimeFactorCertificate.certify 333398785527231491 2 [2, 5, 11, 37243, 81381683813] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime5
    · exact isPrime11
    · exact isPrime37243
    · exact isPrime81381683813
  · change (2 : ZMod 333398785527231491) ^ 333398785527231490 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 333398785527231491) ^ 166699392763615745 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 333398785527231491) ^ 66679757105446298 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 333398785527231491) ^ 30308980502475590 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 333398785527231491) ^ 8951985219430 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 333398785527231491) ^ 4096730 ≠ 1
      reduce_mod_char; decide

private theorem isPrime223 : Nat.Prime 223 := by norm_num

private theorem isPrime3593 : Nat.Prime 3593 := by norm_num

private theorem isPrime433 : Nat.Prime 433 := by norm_num

private theorem isPrime1999 : Nat.Prime 1999 := by norm_num

private theorem isPrime83094433 : Nat.Prime 83094433 := by
  refine PrimeFactorCertificate.certify 83094433 5 [2, 2, 2, 2, 2, 3, 433, 1999] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime2
    · exact isPrime2
    · exact isPrime2
    · exact isPrime2
    · exact isPrime3
    · exact isPrime433
    · exact isPrime1999
  · change (5 : ZMod 83094433) ^ 83094432 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (5 : ZMod 83094433) ^ 41547216 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 83094433) ^ 41547216 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 83094433) ^ 41547216 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 83094433) ^ 41547216 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 83094433) ^ 41547216 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 83094433) ^ 27698144 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 83094433) ^ 191904 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 83094433) ^ 41568 ≠ 1
      reduce_mod_char; decide

private theorem isPrime7165399146457 : Nat.Prime 7165399146457 := by
  refine PrimeFactorCertificate.certify 7165399146457 7 [2, 2, 2, 3, 3593, 83094433] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime2
    · exact isPrime2
    · exact isPrime3
    · exact isPrime3593
    · exact isPrime83094433
  · change (7 : ZMod 7165399146457) ^ 7165399146456 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · change (7 : ZMod 7165399146457) ^ 3582699573228 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 7165399146457) ^ 3582699573228 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 7165399146457) ^ 3582699573228 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 7165399146457) ^ 2388466382152 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 7165399146457) ^ 1994266392 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 7165399146457) ^ 86232 ≠ 1
      reduce_mod_char; decide

private theorem isPrime351534482125180421 : Nat.Prime 351534482125180421 := by
  refine PrimeFactorCertificate.certify 351534482125180421 3 [2, 2, 5, 11, 223, 7165399146457] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime2
    · exact isPrime5
    · exact isPrime11
    · exact isPrime223
    · exact isPrime7165399146457
  · change (3 : ZMod 351534482125180421) ^ 351534482125180420 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 351534482125180421) ^ 175767241062590210 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 351534482125180421) ^ 175767241062590210 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 351534482125180421) ^ 70306896425036084 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 351534482125180421) ^ 31957680193198220 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 351534482125180421) ^ 1576387812220540 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 351534482125180421) ^ 49060 ≠ 1
      reduce_mod_char; decide

private theorem isPrime41 : Nat.Prime 41 := by norm_num

private theorem isPrime601 : Nat.Prime 601 := by norm_num

private theorem isPrime1559 : Nat.Prime 1559 := by norm_num

private theorem isPrime547 : Nat.Prime 547 := by norm_num

private theorem isPrime1777 : Nat.Prime 1777 := by norm_num

private theorem isPrime17496343 : Nat.Prime 17496343 := by
  refine PrimeFactorCertificate.certify 17496343 5 [2, 3, 3, 547, 1777] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime3
    · exact isPrime547
    · exact isPrime1777
  · change (5 : ZMod 17496343) ^ 17496342 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · change (5 : ZMod 17496343) ^ 8748171 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 17496343) ^ 5832114 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 17496343) ^ 5832114 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 17496343) ^ 31986 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 17496343) ^ 9846 ≠ 1
      reduce_mod_char; decide

private theorem isPrime369670178723129351 : Nat.Prime 369670178723129351 := by
  refine PrimeFactorCertificate.certify 369670178723129351 7 [2, 5, 5, 11, 41, 601, 1559, 17496343] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime5
    · exact isPrime5
    · exact isPrime11
    · exact isPrime41
    · exact isPrime601
    · exact isPrime1559
    · exact isPrime17496343
  · change (7 : ZMod 369670178723129351) ^ 369670178723129350 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (7 : ZMod 369670178723129351) ^ 184835089361564675 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 369670178723129351) ^ 73934035744625870 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 369670178723129351) ^ 73934035744625870 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 369670178723129351) ^ 33606379883920850 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 369670178723129351) ^ 9016345822515350 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 369670178723129351) ^ 615091811519350 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 369670178723129351) ^ 237120063324650 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 369670178723129351) ^ 21128425450 ≠ 1
      reduce_mod_char; decide

private theorem isPrime271 : Nat.Prime 271 := by norm_num

private theorem isPrime179 : Nat.Prime 179 := by norm_num

private theorem isPrime14321 : Nat.Prime 14321 := by
  refine PrimeFactorCertificate.certify 14321 3 [2, 2, 2, 2, 5, 179] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime2
    · exact isPrime2
    · exact isPrime2
    · exact isPrime5
    · exact isPrime179
  · change (3 : ZMod 14321) ^ 14320 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 14321) ^ 7160 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 14321) ^ 7160 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 14321) ^ 7160 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 14321) ^ 7160 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 14321) ^ 2864 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 14321) ^ 80 ≠ 1
      reduce_mod_char; decide

private theorem isPrime1460743 : Nat.Prime 1460743 := by
  refine PrimeFactorCertificate.certify 1460743 3 [2, 3, 17, 14321] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime17
    · exact isPrime14321
  · change (3 : ZMod 1460743) ^ 1460742 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · change (3 : ZMod 1460743) ^ 730371 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1460743) ^ 486914 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1460743) ^ 85926 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1460743) ^ 102 ≠ 1
      reduce_mod_char; decide

private theorem isPrime131 : Nat.Prime 131 := by norm_num

private theorem isPrime607 : Nat.Prime 607 := by norm_num

private theorem isPrime1113239 : Nat.Prime 1113239 := by
  refine PrimeFactorCertificate.certify 1113239 7 [2, 7, 131, 607] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime7
    · exact isPrime131
    · exact isPrime607
  · change (7 : ZMod 1113239) ^ 1113238 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · change (7 : ZMod 1113239) ^ 556619 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 1113239) ^ 159034 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 1113239) ^ 8498 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 1113239) ^ 1834 ≠ 1
      reduce_mod_char; decide

private theorem isPrime2226479 : Nat.Prime 2226479 := by
  refine PrimeFactorCertificate.certify 2226479 13 [2, 1113239] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact isPrime2
    · exact isPrime1113239
  · change (13 : ZMod 2226479) ^ 2226478 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · change (13 : ZMod 2226479) ^ 1113239 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 2226479) ^ 2 ≠ 1
      reduce_mod_char; decide

private theorem isPrime387805875321078281 : Nat.Prime 387805875321078281 := by
  refine PrimeFactorCertificate.certify 387805875321078281 3 [2, 2, 2, 5, 11, 271, 1460743, 2226479] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime2
    · exact isPrime2
    · exact isPrime5
    · exact isPrime11
    · exact isPrime271
    · exact isPrime1460743
    · exact isPrime2226479
  · change (3 : ZMod 387805875321078281) ^ 387805875321078280 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 387805875321078281) ^ 193902937660539140 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 387805875321078281) ^ 193902937660539140 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 387805875321078281) ^ 193902937660539140 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 387805875321078281) ^ 77561175064215656 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 387805875321078281) ^ 35255079574643480 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 387805875321078281) ^ 1431017990114680 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 387805875321078281) ^ 265485355960 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 387805875321078281) ^ 174178995320 ≠ 1
      reduce_mod_char; decide

private theorem isPrime47 : Nat.Prime 47 := by norm_num

private theorem isPrime151 : Nat.Prime 151 := by norm_num

private theorem isPrime3643 : Nat.Prime 3643 := by norm_num

private theorem isPrime145721 : Nat.Prime 145721 := by
  refine PrimeFactorCertificate.certify 145721 3 [2, 2, 2, 5, 3643] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime2
    · exact isPrime2
    · exact isPrime5
    · exact isPrime3643
  · change (3 : ZMod 145721) ^ 145720 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 145721) ^ 72860 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 145721) ^ 72860 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 145721) ^ 72860 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 145721) ^ 29144 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 145721) ^ 40 ≠ 1
      reduce_mod_char; decide

private theorem isPrime4373 : Nat.Prime 4373 := by norm_num

private theorem isPrime104953 : Nat.Prime 104953 := by
  refine PrimeFactorCertificate.certify 104953 5 [2, 2, 2, 3, 4373] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime2
    · exact isPrime2
    · exact isPrime3
    · exact isPrime4373
  · change (5 : ZMod 104953) ^ 104952 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · change (5 : ZMod 104953) ^ 52476 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 104953) ^ 52476 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 104953) ^ 52476 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 104953) ^ 34984 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 104953) ^ 24 ≠ 1
      reduce_mod_char; decide

private theorem isPrime3568403 : Nat.Prime 3568403 := by
  refine PrimeFactorCertificate.certify 3568403 2 [2, 17, 104953] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime17
    · exact isPrime104953
  · change (2 : ZMod 3568403) ^ 3568402 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · change (2 : ZMod 3568403) ^ 1784201 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 3568403) ^ 209906 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 3568403) ^ 34 ≠ 1
      reduce_mod_char; decide

private theorem isPrime405941571919027211 : Nat.Prime 405941571919027211 := by
  refine PrimeFactorCertificate.certify 405941571919027211 2 [2, 5, 11, 47, 151, 145721, 3568403] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime5
    · exact isPrime11
    · exact isPrime47
    · exact isPrime151
    · exact isPrime145721
    · exact isPrime3568403
  · change (2 : ZMod 405941571919027211) ^ 405941571919027210 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 405941571919027211) ^ 202970785959513605 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 405941571919027211) ^ 81188314383805442 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 405941571919027211) ^ 36903779265366110 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 405941571919027211) ^ 8637054721681430 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 405941571919027211) ^ 2688354780920710 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 405941571919027211) ^ 2785745170010 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 405941571919027211) ^ 113760013070 ≠ 1
      reduce_mod_char; decide

private theorem isPrime31 : Nat.Prime 31 := by norm_num

private theorem isPrime107 : Nat.Prime 107 := by norm_num

private theorem isPrime59707 : Nat.Prime 59707 := by
  refine PrimeFactorCertificate.certify 59707 3 [2, 3, 3, 31, 107] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime3
    · exact isPrime31
    · exact isPrime107
  · change (3 : ZMod 59707) ^ 59706 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 59707) ^ 29853 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 59707) ^ 19902 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 59707) ^ 19902 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 59707) ^ 1926 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 59707) ^ 558 ≠ 1
      reduce_mod_char; decide

private theorem isPrime2149453 : Nat.Prime 2149453 := by
  refine PrimeFactorCertificate.certify 2149453 5 [2, 2, 3, 3, 59707] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime2
    · exact isPrime3
    · exact isPrime3
    · exact isPrime59707
  · change (5 : ZMod 2149453) ^ 2149452 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · change (5 : ZMod 2149453) ^ 1074726 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 2149453) ^ 1074726 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 2149453) ^ 716484 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 2149453) ^ 716484 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 2149453) ^ 36 ≠ 1
      reduce_mod_char; decide

private theorem isPrime478081336261 : Nat.Prime 478081336261 := by
  refine PrimeFactorCertificate.certify 478081336261 2 [2, 2, 3, 5, 11, 337, 2149453] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime2
    · exact isPrime3
    · exact isPrime5
    · exact isPrime11
    · exact isPrime337
    · exact isPrime2149453
  · change (2 : ZMod 478081336261) ^ 478081336260 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 478081336261) ^ 239040668130 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 478081336261) ^ 239040668130 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 478081336261) ^ 159360445420 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 478081336261) ^ 95616267252 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 478081336261) ^ 43461939660 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 478081336261) ^ 1418638980 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 478081336261) ^ 222420 ≠ 1
      reduce_mod_char; decide

private theorem isPrime22947904140529 : Nat.Prime 22947904140529 := by
  refine PrimeFactorCertificate.certify 22947904140529 41 [2, 2, 2, 2, 3, 478081336261] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime2
    · exact isPrime2
    · exact isPrime2
    · exact isPrime3
    · exact isPrime478081336261
  · change (41 : ZMod 22947904140529) ^ 22947904140528 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · change (41 : ZMod 22947904140529) ^ 11473952070264 ≠ 1
      reduce_mod_char; decide
    · change (41 : ZMod 22947904140529) ^ 11473952070264 ≠ 1
      reduce_mod_char; decide
    · change (41 : ZMod 22947904140529) ^ 11473952070264 ≠ 1
      reduce_mod_char; decide
    · change (41 : ZMod 22947904140529) ^ 11473952070264 ≠ 1
      reduce_mod_char; decide
    · change (41 : ZMod 22947904140529) ^ 7649301380176 ≠ 1
      reduce_mod_char; decide
    · change (41 : ZMod 22947904140529) ^ 48 ≠ 1
      reduce_mod_char; decide

private theorem isPrime1927623947804437 : Nat.Prime 1927623947804437 := by
  refine PrimeFactorCertificate.certify 1927623947804437 14 [2, 2, 3, 7, 22947904140529] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime2
    · exact isPrime3
    · exact isPrime7
    · exact isPrime22947904140529
  · change (14 : ZMod 1927623947804437) ^ 1927623947804436 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · change (14 : ZMod 1927623947804437) ^ 963811973902218 ≠ 1
      reduce_mod_char; decide
    · change (14 : ZMod 1927623947804437) ^ 963811973902218 ≠ 1
      reduce_mod_char; decide
    · change (14 : ZMod 1927623947804437) ^ 642541315934812 ≠ 1
      reduce_mod_char; decide
    · change (14 : ZMod 1927623947804437) ^ 275374849686348 ≠ 1
      reduce_mod_char; decide
    · change (14 : ZMod 1927623947804437) ^ 84 ≠ 1
      reduce_mod_char; decide

private theorem isPrime424077268516976141 : Nat.Prime 424077268516976141 := by
  refine PrimeFactorCertificate.certify 424077268516976141 10 [2, 2, 5, 11, 1927623947804437] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime2
    · exact isPrime5
    · exact isPrime11
    · exact isPrime1927623947804437
  · change (10 : ZMod 424077268516976141) ^ 424077268516976140 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · change (10 : ZMod 424077268516976141) ^ 212038634258488070 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 424077268516976141) ^ 212038634258488070 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 424077268516976141) ^ 84815453703395228 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 424077268516976141) ^ 38552478956088740 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 424077268516976141) ^ 220 ≠ 1
      reduce_mod_char; decide

private theorem isPrime1433 : Nat.Prime 1433 := by norm_num

private theorem isPrime37 : Nat.Prime 37 := by norm_num

private theorem isPrime1733 : Nat.Prime 1733 := by norm_num

private theorem isPrime10399 : Nat.Prime 10399 := by
  refine PrimeFactorCertificate.certify 10399 6 [2, 3, 1733] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime1733
  · change (6 : ZMod 10399) ^ 10398 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · change (6 : ZMod 10399) ^ 5199 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 10399) ^ 3466 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 10399) ^ 6 ≠ 1
      reduce_mod_char; decide

private theorem isPrime1539053 : Nat.Prime 1539053 := by
  refine PrimeFactorCertificate.certify 1539053 2 [2, 2, 37, 10399] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime2
    · exact isPrime37
    · exact isPrime10399
  · change (2 : ZMod 1539053) ^ 1539052 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · change (2 : ZMod 1539053) ^ 769526 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1539053) ^ 769526 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1539053) ^ 41596 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1539053) ^ 148 ≠ 1
      reduce_mod_char; decide

private theorem isPrime3232011301 : Nat.Prime 3232011301 := by
  refine PrimeFactorCertificate.certify 3232011301 2 [2, 2, 3, 5, 5, 7, 1539053] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime2
    · exact isPrime3
    · exact isPrime5
    · exact isPrime5
    · exact isPrime7
    · exact isPrime1539053
  · change (2 : ZMod 3232011301) ^ 3232011300 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 3232011301) ^ 1616005650 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 3232011301) ^ 1616005650 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 3232011301) ^ 1077337100 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 3232011301) ^ 646402260 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 3232011301) ^ 646402260 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 3232011301) ^ 461715900 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 3232011301) ^ 2100 ≠ 1
      reduce_mod_char; decide

private theorem isPrime64840610720663 : Nat.Prime 64840610720663 := by
  refine PrimeFactorCertificate.certify 64840610720663 5 [2, 7, 1433, 3232011301] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime7
    · exact isPrime1433
    · exact isPrime3232011301
  · change (5 : ZMod 64840610720663) ^ 64840610720662 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · change (5 : ZMod 64840610720663) ^ 32420305360331 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 64840610720663) ^ 9262944388666 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 64840610720663) ^ 45248158214 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 64840610720663) ^ 20062 ≠ 1
      reduce_mod_char; decide

private theorem isPrime129681221441327 : Nat.Prime 129681221441327 := by
  refine PrimeFactorCertificate.certify 129681221441327 5 [2, 64840610720663] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact isPrime2
    · exact isPrime64840610720663
  · change (5 : ZMod 129681221441327) ^ 129681221441326 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · change (5 : ZMod 129681221441327) ^ 64840610720663 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 129681221441327) ^ 2 ≠ 1
      reduce_mod_char; decide

private theorem isPrime442212965114925071 : Nat.Prime 442212965114925071 := by
  refine PrimeFactorCertificate.certify 442212965114925071 7 [2, 5, 11, 31, 129681221441327] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime5
    · exact isPrime11
    · exact isPrime31
    · exact isPrime129681221441327
  · change (7 : ZMod 442212965114925071) ^ 442212965114925070 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · change (7 : ZMod 442212965114925071) ^ 221106482557462535 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 442212965114925071) ^ 88442593022985014 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 442212965114925071) ^ 40201178646811370 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 442212965114925071) ^ 14264934358545970 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 442212965114925071) ^ 3410 ≠ 1
      reduce_mod_char; decide

private theorem isPrime3067 : Nat.Prime 3067 := by norm_num

private theorem isPrime12269 : Nat.Prime 12269 := by
  refine PrimeFactorCertificate.certify 12269 2 [2, 2, 3067] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime2
    · exact isPrime3067
  · change (2 : ZMod 12269) ^ 12268 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · change (2 : ZMod 12269) ^ 6134 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 12269) ^ 6134 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 12269) ^ 4 ≠ 1
      reduce_mod_char; decide

private theorem isPrime409 : Nat.Prime 409 := by norm_num

private theorem isPrime53171 : Nat.Prime 53171 := by
  refine PrimeFactorCertificate.certify 53171 2 [2, 5, 13, 409] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime5
    · exact isPrime13
    · exact isPrime409
  · change (2 : ZMod 53171) ^ 53170 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · change (2 : ZMod 53171) ^ 26585 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 53171) ^ 10634 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 53171) ^ 4090 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 53171) ^ 130 ≠ 1
      reduce_mod_char; decide

private theorem isPrime94750723 : Nat.Prime 94750723 := by
  refine PrimeFactorCertificate.certify 94750723 3 [2, 3, 3, 3, 3, 11, 53171] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime3
    · exact isPrime3
    · exact isPrime3
    · exact isPrime11
    · exact isPrime53171
  · change (3 : ZMod 94750723) ^ 94750722 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 94750723) ^ 47375361 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 94750723) ^ 31583574 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 94750723) ^ 31583574 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 94750723) ^ 31583574 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 94750723) ^ 31583574 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 94750723) ^ 8613702 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 94750723) ^ 1782 ≠ 1
      reduce_mod_char; decide

private theorem isPrime20924939168767 : Nat.Prime 20924939168767 := by
  refine PrimeFactorCertificate.certify 20924939168767 3 [2, 3, 3, 12269, 94750723] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime3
    · exact isPrime12269
    · exact isPrime94750723
  · change (3 : ZMod 20924939168767) ^ 20924939168766 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 20924939168767) ^ 10462469584383 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 20924939168767) ^ 6974979722922 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 20924939168767) ^ 6974979722922 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 20924939168767) ^ 1705513014 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 20924939168767) ^ 220842 ≠ 1
      reduce_mod_char; decide

private theorem isPrime460348661712874001 : Nat.Prime 460348661712874001 := by
  refine PrimeFactorCertificate.certify 460348661712874001 12 [2, 2, 2, 2, 5, 5, 5, 11, 20924939168767] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime2
    · exact isPrime2
    · exact isPrime2
    · exact isPrime5
    · exact isPrime5
    · exact isPrime5
    · exact isPrime11
    · exact isPrime20924939168767
  · change (12 : ZMod 460348661712874001) ^ 460348661712874000 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (12 : ZMod 460348661712874001) ^ 230174330856437000 ≠ 1
      reduce_mod_char; decide
    · change (12 : ZMod 460348661712874001) ^ 230174330856437000 ≠ 1
      reduce_mod_char; decide
    · change (12 : ZMod 460348661712874001) ^ 230174330856437000 ≠ 1
      reduce_mod_char; decide
    · change (12 : ZMod 460348661712874001) ^ 230174330856437000 ≠ 1
      reduce_mod_char; decide
    · change (12 : ZMod 460348661712874001) ^ 92069732342574800 ≠ 1
      reduce_mod_char; decide
    · change (12 : ZMod 460348661712874001) ^ 92069732342574800 ≠ 1
      reduce_mod_char; decide
    · change (12 : ZMod 460348661712874001) ^ 92069732342574800 ≠ 1
      reduce_mod_char; decide
    · change (12 : ZMod 460348661712874001) ^ 41849878337534000 ≠ 1
      reduce_mod_char; decide
    · change (12 : ZMod 460348661712874001) ^ 22000 ≠ 1
      reduce_mod_char; decide

private theorem isPrime181 : Nat.Prime 181 := by norm_num

private theorem isPrime2953 : Nat.Prime 2953 := by norm_num

private theorem isPrime7451 : Nat.Prime 7451 := by norm_num

private theorem isPrime1092241 : Nat.Prime 1092241 := by
  refine PrimeFactorCertificate.certify 1092241 11 [2, 2, 2, 2, 3, 3, 5, 37, 41] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime2
    · exact isPrime2
    · exact isPrime2
    · exact isPrime3
    · exact isPrime3
    · exact isPrime5
    · exact isPrime37
    · exact isPrime41
  · change (11 : ZMod 1092241) ^ 1092240 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (11 : ZMod 1092241) ^ 546120 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 1092241) ^ 546120 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 1092241) ^ 546120 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 1092241) ^ 546120 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 1092241) ^ 364080 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 1092241) ^ 364080 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 1092241) ^ 218448 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 1092241) ^ 29520 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 1092241) ^ 26640 ≠ 1
      reduce_mod_char; decide

private theorem isPrime478484358310822931 : Nat.Prime 478484358310822931 := by
  refine PrimeFactorCertificate.certify 478484358310822931 6 [2, 5, 11, 181, 2953, 7451, 1092241] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime5
    · exact isPrime11
    · exact isPrime181
    · exact isPrime2953
    · exact isPrime7451
    · exact isPrime1092241
  · change (6 : ZMod 478484358310822931) ^ 478484358310822930 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (6 : ZMod 478484358310822931) ^ 239242179155411465 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 478484358310822931) ^ 95696871662164586 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 478484358310822931) ^ 43498578028256630 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 478484358310822931) ^ 2643559990667530 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 478484358310822931) ^ 162033307927810 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 478484358310822931) ^ 64217468569430 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 478484358310822931) ^ 438075807730 ≠ 1
      reduce_mod_char; decide

private theorem isPrime277 : Nat.Prime 277 := by norm_num

private theorem isPrime23 : Nat.Prime 23 := by norm_num

private theorem isPrime57731 : Nat.Prime 57731 := by
  refine PrimeFactorCertificate.certify 57731 2 [2, 5, 23, 251] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime5
    · exact isPrime23
    · exact isPrime251
  · change (2 : ZMod 57731) ^ 57730 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · change (2 : ZMod 57731) ^ 28865 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 57731) ^ 11546 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 57731) ^ 2510 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 57731) ^ 230 ≠ 1
      reduce_mod_char; decide

private theorem isPrime139 : Nat.Prime 139 := by norm_num

private theorem isPrime12832759 : Nat.Prime 12832759 := by
  refine PrimeFactorCertificate.certify 12832759 3 [2, 3, 3, 23, 139, 223] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime3
    · exact isPrime23
    · exact isPrime139
    · exact isPrime223
  · change (3 : ZMod 12832759) ^ 12832758 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 12832759) ^ 6416379 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 12832759) ^ 4277586 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 12832759) ^ 4277586 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 12832759) ^ 557946 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 12832759) ^ 92322 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 12832759) ^ 57546 ≠ 1
      reduce_mod_char; decide

private theorem isPrime496620054908771861 : Nat.Prime 496620054908771861 := by
  refine PrimeFactorCertificate.certify 496620054908771861 2 [2, 2, 5, 11, 11, 277, 57731, 12832759] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime2
    · exact isPrime5
    · exact isPrime11
    · exact isPrime11
    · exact isPrime277
    · exact isPrime57731
    · exact isPrime12832759
  · change (2 : ZMod 496620054908771861) ^ 496620054908771860 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 496620054908771861) ^ 248310027454385930 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 496620054908771861) ^ 248310027454385930 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 496620054908771861) ^ 99324010981754372 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 496620054908771861) ^ 45147277718979260 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 496620054908771861) ^ 45147277718979260 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 496620054908771861) ^ 1792852183786180 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 496620054908771861) ^ 8602311668060 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 496620054908771861) ^ 38699398540 ≠ 1
      reduce_mod_char; decide

private theorem isPrime43 : Nat.Prime 43 := by norm_num

private theorem isPrime77659 : Nat.Prime 77659 := by
  refine PrimeFactorCertificate.certify 77659 2 [2, 3, 7, 43, 43] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime7
    · exact isPrime43
    · exact isPrime43
  · change (2 : ZMod 77659) ^ 77658 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 77659) ^ 38829 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 77659) ^ 25886 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 77659) ^ 11094 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 77659) ^ 1806 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 77659) ^ 1806 ≠ 1
      reduce_mod_char; decide

private theorem isPrime773 : Nat.Prime 773 := by norm_num

private theorem isPrime499 : Nat.Prime 499 := by norm_num

private theorem isPrime7795379 : Nat.Prime 7795379 := by
  refine PrimeFactorCertificate.certify 7795379 2 [2, 73, 107, 499] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime73
    · exact isPrime107
    · exact isPrime499
  · change (2 : ZMod 7795379) ^ 7795378 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · change (2 : ZMod 7795379) ^ 3897689 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 7795379) ^ 106786 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 7795379) ^ 72854 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 7795379) ^ 15622 ≠ 1
      reduce_mod_char; decide

private theorem isPrime60258279671 : Nat.Prime 60258279671 := by
  refine PrimeFactorCertificate.certify 60258279671 13 [2, 5, 773, 7795379] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime5
    · exact isPrime773
    · exact isPrime7795379
  · change (13 : ZMod 60258279671) ^ 60258279670 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · change (13 : ZMod 60258279671) ^ 30129139835 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 60258279671) ^ 12051655934 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 60258279671) ^ 77953790 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 60258279671) ^ 7730 ≠ 1
      reduce_mod_char; decide

private theorem isPrime514755751506720791 : Nat.Prime 514755751506720791 := by
  refine PrimeFactorCertificate.certify 514755751506720791 7 [2, 5, 11, 77659, 60258279671] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime5
    · exact isPrime11
    · exact isPrime77659
    · exact isPrime60258279671
  · change (7 : ZMod 514755751506720791) ^ 514755751506720790 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · change (7 : ZMod 514755751506720791) ^ 257377875753360395 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 514755751506720791) ^ 102951150301344158 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 514755751506720791) ^ 46795977409701890 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 514755751506720791) ^ 6628410763810 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 514755751506720791) ^ 8542490 ≠ 1
      reduce_mod_char; decide

private theorem isPrime443 : Nat.Prime 443 := by norm_num

private theorem isPrime8861 : Nat.Prime 8861 := by
  refine PrimeFactorCertificate.certify 8861 2 [2, 2, 5, 443] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime2
    · exact isPrime5
    · exact isPrime443
  · change (2 : ZMod 8861) ^ 8860 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · change (2 : ZMod 8861) ^ 4430 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 8861) ^ 4430 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 8861) ^ 1772 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 8861) ^ 20 ≠ 1
      reduce_mod_char; decide

private theorem isPrime157 : Nat.Prime 157 := by norm_num

private theorem isPrime263 : Nat.Prime 263 := by norm_num

private theorem isPrime1289 : Nat.Prime 1289 := by norm_num

private theorem isPrime136679486233 : Nat.Prime 136679486233 := by
  refine PrimeFactorCertificate.certify 136679486233 5 [2, 2, 2, 3, 107, 157, 263, 1289] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime2
    · exact isPrime2
    · exact isPrime3
    · exact isPrime107
    · exact isPrime157
    · exact isPrime263
    · exact isPrime1289
  · change (5 : ZMod 136679486233) ^ 136679486232 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (5 : ZMod 136679486233) ^ 68339743116 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 136679486233) ^ 68339743116 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 136679486233) ^ 68339743116 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 136679486233) ^ 45559828744 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 136679486233) ^ 1277378376 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 136679486233) ^ 870569976 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 136679486233) ^ 519693864 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 136679486233) ^ 106035288 ≠ 1
      reduce_mod_char; decide

private theorem isPrime532891448104669721 : Nat.Prime 532891448104669721 := by
  refine PrimeFactorCertificate.certify 532891448104669721 3 [2, 2, 2, 5, 11, 8861, 136679486233] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime2
    · exact isPrime2
    · exact isPrime5
    · exact isPrime11
    · exact isPrime8861
    · exact isPrime136679486233
  · change (3 : ZMod 532891448104669721) ^ 532891448104669720 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 532891448104669721) ^ 266445724052334860 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 532891448104669721) ^ 266445724052334860 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 532891448104669721) ^ 266445724052334860 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 532891448104669721) ^ 106578289620933944 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 532891448104669721) ^ 48444677100424520 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 532891448104669721) ^ 60138973942520 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 532891448104669721) ^ 3898840 ≠ 1
      reduce_mod_char; decide

private theorem isPrime1181 : Nat.Prime 1181 := by norm_num

private theorem isPrime5653 : Nat.Prime 5653 := by norm_num

private theorem isPrime3209 : Nat.Prime 3209 := by norm_num

private theorem isPrime8336983 : Nat.Prime 8336983 := by
  refine PrimeFactorCertificate.certify 8336983 3 [2, 3, 433, 3209] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime433
    · exact isPrime3209
  · change (3 : ZMod 8336983) ^ 8336982 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · change (3 : ZMod 8336983) ^ 4168491 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 8336983) ^ 2778994 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 8336983) ^ 19254 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 8336983) ^ 2598 ≠ 1
      reduce_mod_char; decide

private theorem isPrime1001867535822943 : Nat.Prime 1001867535822943 := by
  refine PrimeFactorCertificate.certify 1001867535822943 3 [2, 3, 3, 1181, 5653, 8336983] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime3
    · exact isPrime1181
    · exact isPrime5653
    · exact isPrime8336983
  · change (3 : ZMod 1001867535822943) ^ 1001867535822942 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 1001867535822943) ^ 500933767911471 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1001867535822943) ^ 333955845274314 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1001867535822943) ^ 333955845274314 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1001867535822943) ^ 848321368182 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1001867535822943) ^ 177227584614 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1001867535822943) ^ 120171474 ≠ 1
      reduce_mod_char; decide

private theorem isPrime551027144702618651 : Nat.Prime 551027144702618651 := by
  refine PrimeFactorCertificate.certify 551027144702618651 2 [2, 5, 5, 11, 1001867535822943] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime5
    · exact isPrime5
    · exact isPrime11
    · exact isPrime1001867535822943
  · change (2 : ZMod 551027144702618651) ^ 551027144702618650 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 551027144702618651) ^ 275513572351309325 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 551027144702618651) ^ 110205428940523730 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 551027144702618651) ^ 110205428940523730 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 551027144702618651) ^ 50093376791147150 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 551027144702618651) ^ 550 ≠ 1
      reduce_mod_char; decide

private theorem isPrime241 : Nat.Prime 241 := by norm_num

private theorem isPrime1409 : Nat.Prime 1409 := by norm_num

private theorem isPrime28523797 : Nat.Prime 28523797 := by
  refine PrimeFactorCertificate.certify 28523797 2 [2, 2, 3, 7, 241, 1409] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime2
    · exact isPrime3
    · exact isPrime7
    · exact isPrime241
    · exact isPrime1409
  · change (2 : ZMod 28523797) ^ 28523796 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 28523797) ^ 14261898 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 28523797) ^ 14261898 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 28523797) ^ 9507932 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 28523797) ^ 4074828 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 28523797) ^ 118356 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 28523797) ^ 20244 ≠ 1
      reduce_mod_char; decide

private theorem isPrime2566571254061 : Nat.Prime 2566571254061 := by
  refine PrimeFactorCertificate.certify 2566571254061 2 [2, 2, 5, 11, 409, 28523797] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime2
    · exact isPrime5
    · exact isPrime11
    · exact isPrime409
    · exact isPrime28523797
  · change (2 : ZMod 2566571254061) ^ 2566571254060 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 2566571254061) ^ 1283285627030 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 2566571254061) ^ 1283285627030 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 2566571254061) ^ 513314250812 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 2566571254061) ^ 233324659460 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 2566571254061) ^ 6275235340 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 2566571254061) ^ 89980 ≠ 1
      reduce_mod_char; decide

private theorem isPrime2587103824093489 : Nat.Prime 2587103824093489 := by
  refine PrimeFactorCertificate.certify 2587103824093489 11 [2, 2, 2, 2, 3, 3, 7, 2566571254061] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime2
    · exact isPrime2
    · exact isPrime2
    · exact isPrime3
    · exact isPrime3
    · exact isPrime7
    · exact isPrime2566571254061
  · change (11 : ZMod 2587103824093489) ^ 2587103824093488 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (11 : ZMod 2587103824093489) ^ 1293551912046744 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 2587103824093489) ^ 1293551912046744 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 2587103824093489) ^ 1293551912046744 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 2587103824093489) ^ 1293551912046744 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 2587103824093489) ^ 862367941364496 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 2587103824093489) ^ 862367941364496 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 2587103824093489) ^ 369586260584784 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 2587103824093489) ^ 1008 ≠ 1
      reduce_mod_char; decide

private theorem isPrime569162841300567581 : Nat.Prime 569162841300567581 := by
  refine PrimeFactorCertificate.certify 569162841300567581 3 [2, 2, 5, 11, 2587103824093489] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime2
    · exact isPrime5
    · exact isPrime11
    · exact isPrime2587103824093489
  · change (3 : ZMod 569162841300567581) ^ 569162841300567580 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 569162841300567581) ^ 284581420650283790 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 569162841300567581) ^ 284581420650283790 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 569162841300567581) ^ 113832568260113516 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 569162841300567581) ^ 51742076481869780 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 569162841300567581) ^ 220 ≠ 1
      reduce_mod_char; decide

private theorem isPrime257 : Nat.Prime 257 := by norm_num

private theorem isPrime2237 : Nat.Prime 2237 := by norm_num

private theorem isPrime2299637 : Nat.Prime 2299637 := by
  refine PrimeFactorCertificate.certify 2299637 2 [2, 2, 257, 2237] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime2
    · exact isPrime257
    · exact isPrime2237
  · change (2 : ZMod 2299637) ^ 2299636 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · change (2 : ZMod 2299637) ^ 1149818 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 2299637) ^ 1149818 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 2299637) ^ 8948 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 2299637) ^ 1028 ≠ 1
      reduce_mod_char; decide

private theorem isPrime191 : Nat.Prime 191 := by norm_num

private theorem isPrime487 : Nat.Prime 487 := by norm_num

private theorem isPrime14510653 : Nat.Prime 14510653 := by
  refine PrimeFactorCertificate.certify 14510653 2 [2, 2, 3, 13, 191, 487] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime2
    · exact isPrime3
    · exact isPrime13
    · exact isPrime191
    · exact isPrime487
  · change (2 : ZMod 14510653) ^ 14510652 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 14510653) ^ 7255326 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 14510653) ^ 7255326 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 14510653) ^ 4836884 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 14510653) ^ 1116204 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 14510653) ^ 75972 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 14510653) ^ 29796 ≠ 1
      reduce_mod_char; decide

private theorem isPrime58042613 : Nat.Prime 58042613 := by
  refine PrimeFactorCertificate.certify 58042613 2 [2, 2, 14510653] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime2
    · exact isPrime14510653
  · change (2 : ZMod 58042613) ^ 58042612 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · change (2 : ZMod 58042613) ^ 29021306 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 58042613) ^ 29021306 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 58042613) ^ 4 ≠ 1
      reduce_mod_char; decide

private theorem isPrime5339077617259241 : Nat.Prime 5339077617259241 := by
  refine PrimeFactorCertificate.certify 5339077617259241 3 [2, 2, 2, 5, 2299637, 58042613] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime2
    · exact isPrime2
    · exact isPrime5
    · exact isPrime2299637
    · exact isPrime58042613
  · change (3 : ZMod 5339077617259241) ^ 5339077617259240 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 5339077617259241) ^ 2669538808629620 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 5339077617259241) ^ 2669538808629620 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 5339077617259241) ^ 2669538808629620 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 5339077617259241) ^ 1067815523451848 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 5339077617259241) ^ 2321704520 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 5339077617259241) ^ 91985480 ≠ 1
      reduce_mod_char; decide

private theorem isPrime587298537898516511 : Nat.Prime 587298537898516511 := by
  refine PrimeFactorCertificate.certify 587298537898516511 11 [2, 5, 11, 5339077617259241] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime5
    · exact isPrime11
    · exact isPrime5339077617259241
  · change (11 : ZMod 587298537898516511) ^ 587298537898516510 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · change (11 : ZMod 587298537898516511) ^ 293649268949258255 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 587298537898516511) ^ 117459707579703302 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 587298537898516511) ^ 53390776172592410 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 587298537898516511) ^ 110 ≠ 1
      reduce_mod_char; decide

private theorem isPrime83 : Nat.Prime 83 := by norm_num

private theorem isPrime2685217 : Nat.Prime 2685217 := by
  refine PrimeFactorCertificate.certify 2685217 5 [2, 2, 2, 2, 2, 3, 83, 337] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime2
    · exact isPrime2
    · exact isPrime2
    · exact isPrime2
    · exact isPrime3
    · exact isPrime83
    · exact isPrime337
  · change (5 : ZMod 2685217) ^ 2685216 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (5 : ZMod 2685217) ^ 1342608 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 2685217) ^ 1342608 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 2685217) ^ 1342608 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 2685217) ^ 1342608 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 2685217) ^ 1342608 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 2685217) ^ 895072 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 2685217) ^ 32352 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 2685217) ^ 7968 ≠ 1
      reduce_mod_char; decide

private theorem isPrime919 : Nat.Prime 919 := by norm_num

private theorem isPrime20219 : Nat.Prime 20219 := by
  refine PrimeFactorCertificate.certify 20219 2 [2, 11, 919] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime11
    · exact isPrime919
  · change (2 : ZMod 20219) ^ 20218 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · change (2 : ZMod 20219) ^ 10109 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 20219) ^ 1838 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 20219) ^ 22 ≠ 1
      reduce_mod_char; decide

private theorem isPrime5823073 : Nat.Prime 5823073 := by
  refine PrimeFactorCertificate.certify 5823073 5 [2, 2, 2, 2, 2, 3, 3, 20219] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime2
    · exact isPrime2
    · exact isPrime2
    · exact isPrime2
    · exact isPrime3
    · exact isPrime3
    · exact isPrime20219
  · change (5 : ZMod 5823073) ^ 5823072 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (5 : ZMod 5823073) ^ 2911536 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 5823073) ^ 2911536 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 5823073) ^ 2911536 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 5823073) ^ 2911536 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 5823073) ^ 2911536 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 5823073) ^ 1941024 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 5823073) ^ 1941024 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 5823073) ^ 288 ≠ 1
      reduce_mod_char; decide

private theorem isPrime128107607 : Nat.Prime 128107607 := by
  refine PrimeFactorCertificate.certify 128107607 10 [2, 11, 5823073] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime11
    · exact isPrime5823073
  · change (10 : ZMod 128107607) ^ 128107606 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · change (10 : ZMod 128107607) ^ 64053803 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 128107607) ^ 11646146 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 128107607) ^ 22 ≠ 1
      reduce_mod_char; decide

private theorem isPrime605434234496465441 : Nat.Prime 605434234496465441 := by
  refine PrimeFactorCertificate.certify 605434234496465441 3 [2, 2, 2, 2, 2, 5, 11, 2685217, 128107607] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime2
    · exact isPrime2
    · exact isPrime2
    · exact isPrime2
    · exact isPrime5
    · exact isPrime11
    · exact isPrime2685217
    · exact isPrime128107607
  · change (3 : ZMod 605434234496465441) ^ 605434234496465440 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 605434234496465441) ^ 302717117248232720 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 605434234496465441) ^ 302717117248232720 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 605434234496465441) ^ 302717117248232720 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 605434234496465441) ^ 302717117248232720 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 605434234496465441) ^ 302717117248232720 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 605434234496465441) ^ 121086846899293088 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 605434234496465441) ^ 55039475863315040 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 605434234496465441) ^ 225469388320 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 605434234496465441) ^ 4725981920 ≠ 1
      reduce_mod_char; decide

private theorem isPrime619 : Nat.Prime 619 := by norm_num

private theorem isPrime1553 : Nat.Prime 1553 := by norm_num

private theorem isPrime1861 : Nat.Prime 1861 := by norm_num

private theorem isPrime163 : Nat.Prime 163 := by norm_num

private theorem isPrime3168721 : Nat.Prime 3168721 := by
  refine PrimeFactorCertificate.certify 3168721 7 [2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 163] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime2
    · exact isPrime2
    · exact isPrime2
    · exact isPrime3
    · exact isPrime3
    · exact isPrime3
    · exact isPrime3
    · exact isPrime3
    · exact isPrime5
    · exact isPrime163
  · change (7 : ZMod 3168721) ^ 3168720 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (7 : ZMod 3168721) ^ 1584360 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 3168721) ^ 1584360 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 3168721) ^ 1584360 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 3168721) ^ 1584360 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 3168721) ^ 1056240 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 3168721) ^ 1056240 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 3168721) ^ 1056240 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 3168721) ^ 1056240 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 3168721) ^ 1056240 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 3168721) ^ 633744 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 3168721) ^ 19440 ≠ 1
      reduce_mod_char; decide

private theorem isPrime623569931094414371 : Nat.Prime 623569931094414371 := by
  refine PrimeFactorCertificate.certify 623569931094414371 6 [2, 5, 11, 619, 1553, 1861, 3168721] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime5
    · exact isPrime11
    · exact isPrime619
    · exact isPrime1553
    · exact isPrime1861
    · exact isPrime3168721
  · change (6 : ZMod 623569931094414371) ^ 623569931094414370 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (6 : ZMod 623569931094414371) ^ 311784965547207185 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 623569931094414371) ^ 124713986218882874 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 623569931094414371) ^ 56688175554037670 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 623569931094414371) ^ 1007382764288230 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 623569931094414371) ^ 401526034188290 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 623569931094414371) ^ 335072504618170 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 623569931094414371) ^ 196789155970 ≠ 1
      reduce_mod_char; decide

private theorem isPrime53 : Nat.Prime 53 := by norm_num

private theorem isPrime4931 : Nat.Prime 4931 := by norm_num

private theorem isPrime149 : Nat.Prime 149 := by norm_num

private theorem isPrime229 : Nat.Prime 229 := by norm_num

private theorem isPrime3271 : Nat.Prime 3271 := by norm_num

private theorem isPrime2232195821 : Nat.Prime 2232195821 := by
  refine PrimeFactorCertificate.certify 2232195821 2 [2, 2, 5, 149, 229, 3271] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime2
    · exact isPrime5
    · exact isPrime149
    · exact isPrime229
    · exact isPrime3271
  · change (2 : ZMod 2232195821) ^ 2232195820 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 2232195821) ^ 1116097910 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 2232195821) ^ 1116097910 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 2232195821) ^ 446439164 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 2232195821) ^ 14981180 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 2232195821) ^ 9747580 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 2232195821) ^ 682420 ≠ 1
      reduce_mod_char; decide

private theorem isPrime641705627692363301 : Nat.Prime 641705627692363301 := by
  refine PrimeFactorCertificate.certify 641705627692363301 2 [2, 2, 5, 5, 11, 53, 4931, 2232195821] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime2
    · exact isPrime5
    · exact isPrime5
    · exact isPrime11
    · exact isPrime53
    · exact isPrime4931
    · exact isPrime2232195821
  · change (2 : ZMod 641705627692363301) ^ 641705627692363300 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 641705627692363301) ^ 320852813846181650 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 641705627692363301) ^ 320852813846181650 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 641705627692363301) ^ 128341125538472660 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 641705627692363301) ^ 128341125538472660 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 641705627692363301) ^ 58336875244760300 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 641705627692363301) ^ 12107653352686100 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 641705627692363301) ^ 130137016364300 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 641705627692363301) ^ 287477300 ≠ 1
      reduce_mod_char; decide

private theorem isPrime1723 : Nat.Prime 1723 := by norm_num

private theorem isPrime71 : Nat.Prime 71 := by norm_num

private theorem isPrime401 : Nat.Prime 401 := by norm_num

private theorem isPrime455537 : Nat.Prime 455537 := by
  refine PrimeFactorCertificate.certify 455537 3 [2, 2, 2, 2, 71, 401] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime2
    · exact isPrime2
    · exact isPrime2
    · exact isPrime71
    · exact isPrime401
  · change (3 : ZMod 455537) ^ 455536 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 455537) ^ 227768 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 455537) ^ 227768 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 455537) ^ 227768 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 455537) ^ 227768 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 455537) ^ 6416 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 455537) ^ 1136 ≠ 1
      reduce_mod_char; decide

private theorem isPrime7237 : Nat.Prime 7237 := by norm_num

private theorem isPrime28949 : Nat.Prime 28949 := by
  refine PrimeFactorCertificate.certify 28949 2 [2, 2, 7237] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime2
    · exact isPrime7237
  · change (2 : ZMod 28949) ^ 28948 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · change (2 : ZMod 28949) ^ 14474 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 28949) ^ 14474 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 28949) ^ 4 ≠ 1
      reduce_mod_char; decide

private theorem isPrime1273757 : Nat.Prime 1273757 := by
  refine PrimeFactorCertificate.certify 1273757 2 [2, 2, 11, 28949] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime2
    · exact isPrime11
    · exact isPrime28949
  · change (2 : ZMod 1273757) ^ 1273756 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · change (2 : ZMod 1273757) ^ 636878 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1273757) ^ 636878 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1273757) ^ 115796 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1273757) ^ 44 ≠ 1
      reduce_mod_char; decide

private theorem isPrime7642543 : Nat.Prime 7642543 := by
  refine PrimeFactorCertificate.certify 7642543 3 [2, 3, 1273757] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime1273757
  · change (3 : ZMod 7642543) ^ 7642542 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · change (3 : ZMod 7642543) ^ 3821271 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 7642543) ^ 2547514 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 7642543) ^ 6 ≠ 1
      reduce_mod_char; decide

private theorem isPrime659841324290312231 : Nat.Prime 659841324290312231 := by
  refine PrimeFactorCertificate.certify 659841324290312231 7 [2, 5, 11, 1723, 455537, 7642543] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime5
    · exact isPrime11
    · exact isPrime1723
    · exact isPrime455537
    · exact isPrime7642543
  · change (7 : ZMod 659841324290312231) ^ 659841324290312230 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · change (7 : ZMod 659841324290312231) ^ 329920662145156115 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 659841324290312231) ^ 131968264858062446 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 659841324290312231) ^ 59985574935482930 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 659841324290312231) ^ 382960722165010 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 659841324290312231) ^ 1448491174790 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 659841324290312231) ^ 86337927610 ≠ 1
      reduce_mod_char; decide

private theorem isPrime7919 : Nat.Prime 7919 := by norm_num

private theorem isPrime97 : Nat.Prime 97 := by norm_num

private theorem isPrime307 : Nat.Prime 307 := by norm_num

private theorem isPrime168851 : Nat.Prime 168851 := by
  refine PrimeFactorCertificate.certify 168851 6 [2, 5, 5, 11, 307] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime5
    · exact isPrime5
    · exact isPrime11
    · exact isPrime307
  · change (6 : ZMod 168851) ^ 168850 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · change (6 : ZMod 168851) ^ 84425 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 168851) ^ 33770 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 168851) ^ 33770 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 168851) ^ 15350 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 168851) ^ 550 ≠ 1
      reduce_mod_char; decide

private theorem isPrime3039319 : Nat.Prime 3039319 := by
  refine PrimeFactorCertificate.certify 3039319 15 [2, 3, 3, 168851] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime3
    · exact isPrime168851
  · change (15 : ZMod 3039319) ^ 3039318 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · change (15 : ZMod 3039319) ^ 1519659 ≠ 1
      reduce_mod_char; decide
    · change (15 : ZMod 3039319) ^ 1013106 ≠ 1
      reduce_mod_char; decide
    · change (15 : ZMod 3039319) ^ 1013106 ≠ 1
      reduce_mod_char; decide
    · change (15 : ZMod 3039319) ^ 18 ≠ 1
      reduce_mod_char; decide

private theorem isPrime194577202381 : Nat.Prime 194577202381 := by
  refine PrimeFactorCertificate.certify 194577202381 2 [2, 2, 3, 5, 11, 97, 3039319] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime2
    · exact isPrime3
    · exact isPrime5
    · exact isPrime11
    · exact isPrime97
    · exact isPrime3039319
  · change (2 : ZMod 194577202381) ^ 194577202380 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 194577202381) ^ 97288601190 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 194577202381) ^ 97288601190 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 194577202381) ^ 64859067460 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 194577202381) ^ 38915440476 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 194577202381) ^ 17688836580 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 194577202381) ^ 2005950540 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 194577202381) ^ 64020 ≠ 1
      reduce_mod_char; decide

private theorem isPrime677977020888261161 : Nat.Prime 677977020888261161 := by
  refine PrimeFactorCertificate.certify 677977020888261161 6 [2, 2, 2, 5, 11, 7919, 194577202381] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime2
    · exact isPrime2
    · exact isPrime5
    · exact isPrime11
    · exact isPrime7919
    · exact isPrime194577202381
  · change (6 : ZMod 677977020888261161) ^ 677977020888261160 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (6 : ZMod 677977020888261161) ^ 338988510444130580 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 677977020888261161) ^ 338988510444130580 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 677977020888261161) ^ 338988510444130580 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 677977020888261161) ^ 135595404177652232 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 677977020888261161) ^ 61634274626205560 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 677977020888261161) ^ 85613969047640 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 677977020888261161) ^ 3484360 ≠ 1
      reduce_mod_char; decide

private theorem isPrime421 : Nat.Prime 421 := by norm_num

private theorem isPrime211 : Nat.Prime 211 := by norm_num

private theorem isPrime43889 : Nat.Prime 43889 := by
  refine PrimeFactorCertificate.certify 43889 3 [2, 2, 2, 2, 13, 211] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime2
    · exact isPrime2
    · exact isPrime2
    · exact isPrime13
    · exact isPrime211
  · change (3 : ZMod 43889) ^ 43888 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 43889) ^ 21944 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 43889) ^ 21944 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 43889) ^ 21944 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 43889) ^ 21944 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 43889) ^ 3376 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 43889) ^ 208 ≠ 1
      reduce_mod_char; decide

private theorem isPrime103 : Nat.Prime 103 := by norm_num

private theorem isPrime375127 : Nat.Prime 375127 := by
  refine PrimeFactorCertificate.certify 375127 6 [2, 3, 103, 607] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime103
    · exact isPrime607
  · change (6 : ZMod 375127) ^ 375126 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · change (6 : ZMod 375127) ^ 187563 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 375127) ^ 125042 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 375127) ^ 3642 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 375127) ^ 618 ≠ 1
      reduce_mod_char; decide

private theorem isPrime696112717486210091 : Nat.Prime 696112717486210091 := by
  refine PrimeFactorCertificate.certify 696112717486210091 2 [2, 5, 11, 11, 83, 421, 43889, 375127] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime5
    · exact isPrime11
    · exact isPrime11
    · exact isPrime83
    · exact isPrime421
    · exact isPrime43889
    · exact isPrime375127
  · change (2 : ZMod 696112717486210091) ^ 696112717486210090 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 696112717486210091) ^ 348056358743105045 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 696112717486210091) ^ 139222543497242018 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 696112717486210091) ^ 63282974316928190 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 696112717486210091) ^ 63282974316928190 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 696112717486210091) ^ 8386900210677230 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 696112717486210091) ^ 1653474388328290 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 696112717486210091) ^ 15860755940810 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 696112717486210091) ^ 1855672125670 ≠ 1
      reduce_mod_char; decide

theorem target_bound : target_pred (27) := by
  refine ⟨224584605939537911, 18135696597948930, 27, by decide, le_rfl, ?_⟩
  intro j hj
  interval_cases j
  · exact isPrime224584605939537911
  · exact isPrime242720302537486841
  · exact isPrime260855999135435771
  · exact isPrime278991695733384701
  · exact isPrime297127392331333631
  · exact isPrime315263088929282561
  · exact isPrime333398785527231491
  · exact isPrime351534482125180421
  · exact isPrime369670178723129351
  · exact isPrime387805875321078281
  · exact isPrime405941571919027211
  · exact isPrime424077268516976141
  · exact isPrime442212965114925071
  · exact isPrime460348661712874001
  · exact isPrime478484358310822931
  · exact isPrime496620054908771861
  · exact isPrime514755751506720791
  · exact isPrime532891448104669721
  · exact isPrime551027144702618651
  · exact isPrime569162841300567581
  · exact isPrime587298537898516511
  · exact isPrime605434234496465441
  · exact isPrime623569931094414371
  · exact isPrime641705627692363301
  · exact isPrime659841324290312231
  · exact isPrime677977020888261161
  · exact isPrime696112717486210091

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
