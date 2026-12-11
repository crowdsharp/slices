import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Ineq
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
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ky/b45-kynea-primes-count-n-le-25/ (exclude .lake/) -/


namespace SharpBounds

/-- Kynea Near-Square Prime Count #{1 ≤ n ≤ 25 : (2ⁿ + 1)² − 2 = 4ⁿ + 2^{n+1} − 1 Prime} ≥ C (Exact 12) (`|{1 <= n <= 25 : 4^n + 2^(n + 1) - 1 prime}| >= C  (9 -> sharp 12)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 1 25).filter (fun n => Nat.Prime (4 ^ n + 2 ^ (n + 1) - 1))).card : ℕ) : ℝ)

set_option maxRecDepth 4096

private theorem prime7 : Nat.Prime 7 := by norm_num

private theorem prime23 : Nat.Prime 23 := by norm_num

private theorem prime79 : Nat.Prime 79 := by norm_num

private theorem prime1087 : Nat.Prime 1087 := by norm_num

private theorem prime2 : Nat.Prime 2 := by norm_num

private theorem prime33023 : Nat.Prime 33023 := by norm_num

private theorem prime66047 : Nat.Prime 66047 := by
  refine PrimeFactorCertificate.certify 66047 5 [2, 33023] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact prime2
    · exact prime33023
  · change (5 : ZMod 66047) ^ 66046 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · change (5 : ZMod 66047) ^ 33023 ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 66047) ^ 2 ≠ 1
      reduce_mod_char
      decide

private theorem prime3 : Nat.Prime 3 := by norm_num

private theorem prime1907 : Nat.Prime 1907 := by norm_num

private theorem prime263167 : Nat.Prime 263167 := by
  refine PrimeFactorCertificate.certify 263167 6 [2, 3, 23, 1907] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime23
    · exact prime1907
  · change (6 : ZMod 263167) ^ 263166 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · change (6 : ZMod 263167) ^ 131583 ≠ 1
      reduce_mod_char
      decide
    · change (6 : ZMod 263167) ^ 87722 ≠ 1
      reduce_mod_char
      decide
    · change (6 : ZMod 263167) ^ 11442 ≠ 1
      reduce_mod_char
      decide
    · change (6 : ZMod 263167) ^ 138 ≠ 1
      reduce_mod_char
      decide

private theorem prime11 : Nat.Prime 11 := by norm_num

private theorem prime31 : Nat.Prime 31 := by norm_num

private theorem prime293 : Nat.Prime 293 := by norm_num

private theorem prime762973 : Nat.Prime 762973 := by
  refine PrimeFactorCertificate.certify 762973 2 [2, 2, 3, 7, 31, 293] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime31
    · exact prime293
  · change (2 : ZMod 762973) ^ 762972 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 762973) ^ 381486 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 762973) ^ 381486 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 762973) ^ 254324 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 762973) ^ 108996 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 762973) ^ 24612 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 762973) ^ 2604 ≠ 1
      reduce_mod_char
      decide

private theorem prime16785407 : Nat.Prime 16785407 := by
  refine PrimeFactorCertificate.certify 16785407 5 [2, 11, 762973] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime11
    · exact prime762973
  · change (5 : ZMod 16785407) ^ 16785406 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · change (5 : ZMod 16785407) ^ 8392703 ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 16785407) ^ 1525946 ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 16785407) ^ 22 ≠ 1
      reduce_mod_char
      decide

private theorem prime13 : Nat.Prime 13 := by norm_num

private theorem prime5 : Nat.Prime 5 := by norm_num

private theorem prime607 : Nat.Prime 607 := by norm_num

private theorem prime13766761 : Nat.Prime 13766761 := by
  refine PrimeFactorCertificate.certify 13766761 13 [2, 2, 2, 3, 3, 3, 3, 5, 7, 607] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime3
    · exact prime3
    · exact prime3
    · exact prime3
    · exact prime5
    · exact prime7
    · exact prime607
  · change (13 : ZMod 13766761) ^ 13766760 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (13 : ZMod 13766761) ^ 6883380 ≠ 1
      reduce_mod_char
      decide
    · change (13 : ZMod 13766761) ^ 6883380 ≠ 1
      reduce_mod_char
      decide
    · change (13 : ZMod 13766761) ^ 6883380 ≠ 1
      reduce_mod_char
      decide
    · change (13 : ZMod 13766761) ^ 4588920 ≠ 1
      reduce_mod_char
      decide
    · change (13 : ZMod 13766761) ^ 4588920 ≠ 1
      reduce_mod_char
      decide
    · change (13 : ZMod 13766761) ^ 4588920 ≠ 1
      reduce_mod_char
      decide
    · change (13 : ZMod 13766761) ^ 4588920 ≠ 1
      reduce_mod_char
      decide
    · change (13 : ZMod 13766761) ^ 2753352 ≠ 1
      reduce_mod_char
      decide
    · change (13 : ZMod 13766761) ^ 1966680 ≠ 1
      reduce_mod_char
      decide
    · change (13 : ZMod 13766761) ^ 22680 ≠ 1
      reduce_mod_char
      decide

private theorem prime1073807359 : Nat.Prime 1073807359 := by
  refine PrimeFactorCertificate.certify 1073807359 6 [2, 3, 13, 13766761] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime13
    · exact prime13766761
  · change (6 : ZMod 1073807359) ^ 1073807358 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · change (6 : ZMod 1073807359) ^ 536903679 ≠ 1
      reduce_mod_char
      decide
    · change (6 : ZMod 1073807359) ^ 357935786 ≠ 1
      reduce_mod_char
      decide
    · change (6 : ZMod 1073807359) ^ 82600566 ≠ 1
      reduce_mod_char
      decide
    · change (6 : ZMod 1073807359) ^ 78 ≠ 1
      reduce_mod_char
      decide

private theorem prime17 : Nat.Prime 17 := by norm_num

private theorem prime257 : Nat.Prime 257 := by norm_num

private theorem prime331 : Nat.Prime 331 := by norm_num

private theorem prime2863355221 : Nat.Prime 2863355221 := by
  refine PrimeFactorCertificate.certify 2863355221 7 [2, 2, 3, 3, 5, 11, 17, 257, 331] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime2
    · exact prime3
    · exact prime3
    · exact prime5
    · exact prime11
    · exact prime17
    · exact prime257
    · exact prime331
  · change (7 : ZMod 2863355221) ^ 2863355220 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (7 : ZMod 2863355221) ^ 1431677610 ≠ 1
      reduce_mod_char
      decide
    · change (7 : ZMod 2863355221) ^ 1431677610 ≠ 1
      reduce_mod_char
      decide
    · change (7 : ZMod 2863355221) ^ 954451740 ≠ 1
      reduce_mod_char
      decide
    · change (7 : ZMod 2863355221) ^ 954451740 ≠ 1
      reduce_mod_char
      decide
    · change (7 : ZMod 2863355221) ^ 572671044 ≠ 1
      reduce_mod_char
      decide
    · change (7 : ZMod 2863355221) ^ 260305020 ≠ 1
      reduce_mod_char
      decide
    · change (7 : ZMod 2863355221) ^ 168432660 ≠ 1
      reduce_mod_char
      decide
    · change (7 : ZMod 2863355221) ^ 11141460 ≠ 1
      reduce_mod_char
      decide
    · change (7 : ZMod 2863355221) ^ 8650620 ≠ 1
      reduce_mod_char
      decide

private theorem prime17180131327 : Nat.Prime 17180131327 := by
  refine PrimeFactorCertificate.certify 17180131327 3 [2, 3, 2863355221] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime2863355221
  · change (3 : ZMod 17180131327) ^ 17180131326 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · change (3 : ZMod 17180131327) ^ 8590065663 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 17180131327) ^ 5726710442 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 17180131327) ^ 6 ≠ 1
      reduce_mod_char
      decide

private theorem prime11159 : Nat.Prime 11159 := by norm_num

private theorem prime71 : Nat.Prime 71 := by norm_num

private theorem prime139 : Nat.Prime 139 := by norm_num

private theorem prime3079129 : Nat.Prime 3079129 := by
  refine PrimeFactorCertificate.certify 3079129 19 [2, 2, 2, 3, 13, 71, 139] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime3
    · exact prime13
    · exact prime71
    · exact prime139
  · change (19 : ZMod 3079129) ^ 3079128 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (19 : ZMod 3079129) ^ 1539564 ≠ 1
      reduce_mod_char
      decide
    · change (19 : ZMod 3079129) ^ 1539564 ≠ 1
      reduce_mod_char
      decide
    · change (19 : ZMod 3079129) ^ 1539564 ≠ 1
      reduce_mod_char
      decide
    · change (19 : ZMod 3079129) ^ 1026376 ≠ 1
      reduce_mod_char
      decide
    · change (19 : ZMod 3079129) ^ 236856 ≠ 1
      reduce_mod_char
      decide
    · change (19 : ZMod 3079129) ^ 43368 ≠ 1
      reduce_mod_char
      decide
    · change (19 : ZMod 3079129) ^ 22152 ≠ 1
      reduce_mod_char
      decide

private theorem prime68720001023 : Nat.Prime 68720001023 := by
  refine PrimeFactorCertificate.certify 68720001023 5 [2, 11159, 3079129] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact prime2
    · exact prime11159
    · exact prime3079129
  · change (5 : ZMod 68720001023) ^ 68720001022 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · change (5 : ZMod 68720001023) ^ 34360000511 ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 68720001023) ^ 6158258 ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 68720001023) ^ 22318 ≠ 1
      reduce_mod_char
      decide

private theorem prime877 : Nat.Prime 877 := by norm_num

private theorem prime733 : Nat.Prime 733 := by norm_num

private theorem prime5279 : Nat.Prime 5279 := by norm_num

private theorem prime835813513 : Nat.Prime 835813513 := by
  refine PrimeFactorCertificate.certify 835813513 5 [2, 2, 2, 3, 3, 3, 733, 5279] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime2
    · exact prime2
    · exact prime3
    · exact prime3
    · exact prime3
    · exact prime733
    · exact prime5279
  · change (5 : ZMod 835813513) ^ 835813512 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (5 : ZMod 835813513) ^ 417906756 ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 835813513) ^ 417906756 ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 835813513) ^ 417906756 ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 835813513) ^ 278604504 ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 835813513) ^ 278604504 ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 835813513) ^ 278604504 ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 835813513) ^ 1140264 ≠ 1
      reduce_mod_char
      decide
    · change (5 : ZMod 835813513) ^ 158328 ≠ 1
      reduce_mod_char
      decide

private theorem prime4398050705407 : Nat.Prime 4398050705407 := by
  refine PrimeFactorCertificate.certify 4398050705407 3 [2, 3, 877, 835813513] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime877
    · exact prime835813513
  · change (3 : ZMod 4398050705407) ^ 4398050705406 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · change (3 : ZMod 4398050705407) ^ 2199025352703 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 4398050705407) ^ 1466016901802 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 4398050705407) ^ 5014881078 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 4398050705407) ^ 5262 ≠ 1
      reduce_mod_char
      decide

private theorem prime59 : Nat.Prime 59 := by norm_num

private theorem prime743 : Nat.Prime 743 := by norm_num

private theorem prime5209 : Nat.Prime 5209 := by norm_num

private theorem prime51361 : Nat.Prime 51361 := by norm_num

private theorem prime70368760954879 : Nat.Prime 70368760954879 := by
  refine PrimeFactorCertificate.certify 70368760954879 3 [2, 3, 59, 743, 5209, 51361] rfl ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime59
    · exact prime743
    · exact prime5209
    · exact prime51361
  · change (3 : ZMod 70368760954879) ^ 70368760954878 = 1
    reduce_mod_char
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 70368760954879) ^ 35184380477439 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 70368760954879) ^ 23456253651626 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 70368760954879) ^ 1192690863642 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 70368760954879) ^ 94708964946 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 70368760954879) ^ 13509072942 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 70368760954879) ^ 1370081598 ≠ 1
      reduce_mod_char
      decide

theorem target_bound : target_pred (12) := by
  let hits : Finset ℕ := {1, 2, 3, 5, 8, 9, 12, 15, 17, 18, 21, 23}
  have hs : hits ⊆ (Finset.Icc 1 25).filter (fun n => Nat.Prime (4 ^ n + 2 ^ (n+1) - 1)) := by
    intro n hn
    simp only [hits, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨by decide, prime7⟩
    · exact Finset.mem_filter.mpr ⟨by decide, prime23⟩
    · exact Finset.mem_filter.mpr ⟨by decide, prime79⟩
    · exact Finset.mem_filter.mpr ⟨by decide, prime1087⟩
    · exact Finset.mem_filter.mpr ⟨by decide, prime66047⟩
    · exact Finset.mem_filter.mpr ⟨by decide, prime263167⟩
    · exact Finset.mem_filter.mpr ⟨by decide, prime16785407⟩
    · exact Finset.mem_filter.mpr ⟨by decide, prime1073807359⟩
    · exact Finset.mem_filter.mpr ⟨by decide, prime17180131327⟩
    · exact Finset.mem_filter.mpr ⟨by decide, prime68720001023⟩
    · exact Finset.mem_filter.mpr ⟨by decide, prime4398050705407⟩
    · exact Finset.mem_filter.mpr ⟨by decide, prime70368760954879⟩
  have hc : hits.card = 12 := by decide
  have hn := Finset.card_le_card hs
  rw [hc] at hn
  unfold target_pred
  exact_mod_cast hn

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
