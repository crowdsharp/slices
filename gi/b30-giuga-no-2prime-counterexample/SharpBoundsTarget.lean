/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under gi/b33-giuga-strong-min-prime-factors-elem/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Squarefree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- @donor: finite-prime-counting-by-trial-division | Certifies prime counts using a kernel-reducible list and bounded trial division. -/
namespace FinitePrimeCount

def primeTest (r p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range (min r p)).all (fun d => decide (d < 2 ∨ p % d ≠ 0))

theorem primeTest_iff {r p : ℕ} (hpr : p < r * r) : primeTest r p = true ↔ Nat.Prime p := by
  constructor
  · intro h
    obtain ⟨hp, hd⟩ := Bool.and_eq_true_iff.mp h
    have hmin : 2 ≤ p := of_decide_eq_true hp
    refine Nat.prime_def_le_sqrt.mpr ⟨hmin, ?_⟩
    intro d hd2 hdp hdiv
    have hrange : d < min r p := lt_min (lt_of_le_of_lt hdp (Nat.sqrt_lt.mpr hpr))
      (lt_of_le_of_lt hdp (Nat.sqrt_lt_self (by omega)))
    have htest := List.all_eq_true.mp hd d (List.mem_range.mpr hrange)
    rcases of_decide_eq_true htest with hsmall | hmod
    · exact (Nat.not_lt_of_ge hd2) hsmall
    · exact hmod (Nat.mod_eq_zero_of_dvd hdiv)
  · intro hprime
    refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true hprime.two_le, List.all_eq_true.mpr ?_⟩
    intro d hd
    have hdp := (lt_min_iff.mp (List.mem_range.mp hd)).2
    by_cases h₂ : d < 2
    · exact decide_eq_true (Or.inl h₂)
    · exact decide_eq_true (Or.inr (fun hmod =>
        (Nat.prime_def_lt'.mp hprime).2 d (Nat.le_of_not_gt h₂) hdp
          (Nat.dvd_of_mod_eq_zero hmod)))

def values (r n : ℕ) : List ℕ := (List.range (n + 1)).filter (primeTest r)

theorem values_eq_primesLE {r n : ℕ} (hn : n < r * r) :
    (values r n).toFinset = Nat.primesLE n := by
  ext p
  rw [values, List.mem_toFinset, List.mem_filter, List.mem_range, Nat.lt_succ_iff, Nat.mem_primesLE]
  constructor
  · rintro ⟨hp, hprime⟩
    exact ⟨hp, (primeTest_iff (hp.trans_lt hn)).mp hprime⟩
  · rintro ⟨hp, hprime⟩
    exact ⟨hp, (primeTest_iff (hp.trans_lt hn)).mpr hprime⟩

theorem count_correct {r n : ℕ} (hn : n < r * r) : Nat.primeCounting n = (values r n).length := by
  rw [← Nat.primesLE_card_eq_primeCounting, ← values_eq_primesLE hn]
  exact List.toFinset_card_of_nodup (List.nodup_range.filter _)

example : Nat.primeCounting 30 = 10 := (count_correct (r := 6) (by decide)).trans rfl

theorem filteredCount_correct {lo hi : ℕ} {f : ℕ → Bool} {P : ℕ → Prop} [DecidablePred P]
    (h : ∀ p, lo ≤ p → p ≤ hi → (f p = true ↔ P p)) :
    ((Finset.Icc lo hi).filter P).card =
      ((List.range (hi + 1)).filter (fun p => decide (lo ≤ p) && f p)).length := by
  let s := (List.range (hi + 1)).filter (fun p => decide (lo ≤ p) && f p)
  have hs : ((Finset.Icc lo hi).filter P) = s.toFinset := by
    ext p
    simp only [s, Finset.mem_filter, Finset.mem_Icc, List.mem_toFinset, List.mem_filter,
      List.mem_range, Nat.lt_succ_iff, Bool.and_eq_true]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hp⟩
      exact ⟨hhi, decide_eq_true hlo, (h p hlo hhi).mpr hp⟩
    · rintro ⟨hhi, hlo, hp⟩
      have ha := of_decide_eq_true hlo
      exact ⟨⟨ha, hhi⟩, (h p ha hhi).mp hp⟩
  rw [hs]
  exact List.toFinset_card_of_nodup (List.nodup_range.filter _)

example : ((Finset.Icc 2 10).filter fun p => Nat.Prime p).card = 4 := by
  refine (filteredCount_correct (f := primeTest 4) ?_).trans rfl
  intro p _ hp
  exact primeTest_iff (by omega)

end FinitePrimeCount
/- @end_donor -/

/- @donor: giuga-prime-factor-exclusion | Excludes the residue class one modulo any other prime divisor in a strong Giuga factor set. -/
section CrowdSharpDonor

theorem giuga_forbid_other_residue {n d p : ℕ} (hn : 0 < n) (hd : d.Prime)
    (hp : p.Prime) (hdn : d ∣ n) (hpn : p ∣ n) (hne : d ≠ p)
    (horder : (p - 1) ∣ (n / p - 1)) : ¬ d ∣ p - 1 := by
  have hcop := (Nat.coprime_primes hd hp).mpr hne
  have hmul : d ∣ p * (n / p) := by rwa [Nat.mul_div_cancel' hpn]
  have hquot := hcop.dvd_of_dvd_mul_left hmul
  have hpos : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd hn hpn) hp.pos
  intro hdiv
  have hsub := Nat.dvd_sub hquot (hdiv.trans horder)
  have hone : n / p - (n / p - 1) = 1 := by omega
  exact hd.not_dvd_one (hone ▸ hsub)

example {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (h3 : 3 ∣ n)
    (hpn : p ∣ n) (hne : 3 ≠ p) (h : (p - 1) ∣ (n / p - 1)) : ¬ 3 ∣ p - 1 :=
  giuga_forbid_other_residue hn Nat.prime_three hp h3 hpn hne h

end CrowdSharpDonor
/- @end_donor -/


namespace SharpBounds

/-- Elementary Normal-Factor Lower Bound ω(n) ≥ C on Strong Giuga Counterexamples (`Every composite n with p | (n/p - 1) and (p - 1) | (n/p - 1) for all p | n has omega(n) >= C`). -/
def target_pred (K : ℝ) : Prop :=
  2 ≤ K ∧ ∀ n : ℕ, 2 ≤ n → ¬ Nat.Prime n → Squarefree n →
    (∀ p : ℕ, Nat.Prime p → p ∣ n → p ∣ (n / p - 1) ∧ (p - 1) ∣ (n / p - 1)) →
    K ≤ (n.primeFactors.card : ℝ)

open Finset

private def giugaSum (n : ℕ) : ℕ :=
  1 + ∑ k ∈ range n, k ^ (n-1)

private theorem primePowerSum (p e : ℕ) [Fact (Nat.Prime p)] (he : 0 < e) :
    (∑ x : ZMod p, x^e) = if p-1 ∣ e then -1 else 0 := by
  classical
  let emb : (ZMod p)ˣ ↪ ZMod p := ⟨fun u => u,Units.val_injective⟩
  have hm : univ.map emb = univ \ ({0} : Finset (ZMod p)) := by
    ext x
    simpa only [mem_map,mem_univ,Function.Embedding.coeFn_mk,true_and,mem_sdiff,mem_singleton,emb] using!
      (isUnit_iff_ne_zero : IsUnit x ↔ x ≠ 0)
  calc
    _ = ∑ x ∈ univ \ ({0} : Finset (ZMod p)), x^e := by
      rw [← sum_sdiff (subset_univ ({0} : Finset (ZMod p))),sum_singleton,zero_pow he.ne',add_zero]
    _ = ∑ u : (ZMod p)ˣ, (((u : ZMod p)^e) : ZMod p) := by
      rw [← hm,sum_map]
      rfl
    _ = _ := by
      simpa using FiniteField.sum_pow_units (ZMod p) e

private theorem completeResidueRange (p e : ℕ) [Fact (Nat.Prime p)] :
    (∑ k ∈ range p, ((k:ZMod p)^e)) = ∑ z : ZMod p,z^e := by
  let equiv : Fin p ≃ ZMod p :=
    { toFun := fun i => (i.val : ZMod p)
      invFun := fun z => ⟨z.val,ZMod.val_lt z⟩
      left_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt)
      right_inv := ZMod.natCast_zmod_val }
  rw [← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv equiv _ _ (fun _ => rfl)

private theorem residueBlocks (p d e : ℕ) [Fact (Nat.Prime p)] :
    (∑ k ∈ range (p*d), ((k:ZMod p)^e)) = (d:ZMod p)*(∑ z : ZMod p,z^e) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    have h (k : ℕ) : (((p*d+k:ℕ):ZMod p)^e) = (k:ZMod p)^e := by
      simp [Nat.cast_add,Nat.cast_mul]
    simp_rw [h, completeResidueRange p e]
    rw [Nat.cast_succ,add_mul,one_mul]

private theorem residueBlockGiuga (n p : ℕ) (hn : 2 ≤ n) (hp : Nat.Prime p) (hpn : p ∣ n) :
    p ∣ giugaSum n ↔ p ∣ (n/p-1) ∧ (p-1) ∣ (n/p-1) := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  let d := n/p
  have hm : p*d = n := Nat.mul_div_cancel' hpn
  have hd : 1 ≤ d := Nat.div_pos (Nat.le_of_dvd (by omega) hpn) hp.pos
  have hdn : d ≤ n := Nat.div_le_self _ _
  have hsub : (p-1)*d = n-d := by rw [Nat.sub_mul,one_mul,hm]
  have hadd : n-1 = (p-1)*d+(d-1) := by rw [hsub]; omega
  have hperiod : (p-1) ∣ (n-1) ↔ (p-1) ∣ (d-1) := by
    rw [hadd]
    exact (Nat.dvd_add_iff_right (dvd_mul_right (p-1) d)).symm
  have hcast : p ∣ (d-1) ↔ (d:ZMod p) = 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hd, Nat.cast_one, sub_eq_zero]
  have hvalue : (giugaSum n : ZMod p) =
      1 + (d : ZMod p)*(if p-1 ∣ n-1 then -1 else 0) := by
    simp only [giugaSum,Nat.cast_add,Nat.cast_one,Nat.cast_sum,Nat.cast_pow]
    have hblock := residueBlocks p d (n-1)
    rw [hm, primePowerSum p (n-1) (by omega)] at hblock
    rw [hblock]
  rw [← ZMod.natCast_eq_zero_iff,hvalue,← hperiod,hcast]
  by_cases h : (p-1) ∣ (n-1)
  · simp only [h, if_true, mul_neg, mul_one, ← sub_eq_add_neg, and_true, sub_eq_zero]
    exact eq_comm
  · simp [h]

private theorem allPrimeDivisorsDvd {n m : ℕ} (hSq : Squarefree n)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ m) : n ∣ m := by
  classical
  have prodDiv (s : Finset ℕ) (hs : s ⊆ n.primeFactors) : (∏ p ∈ s,p) ∣ m := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hp ih =>
      have hps := Nat.mem_primeFactors.mp (hs (mem_insert_self p s))
      have hsub : s ⊆ n.primeFactors := fun q hq => hs (mem_insert_of_mem hq)
      have hcop : Nat.Coprime p (∏ q ∈ s,q) := Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hps.1 (Nat.prime_of_mem_primeFactors (hsub hq))).2
          (fun he => hp (he ▸ hq))
      rw [prod_insert hp]
      exact hcop.mul_dvd_of_dvd_of_dvd (h p hps.1 hps.2.1) (ih hsub)
  rw [← Nat.prod_primeFactors_of_squarefree hSq]
  exact prodDiv n.primeFactors (Subset.rfl)

private theorem giugaEquivalence (n : ℕ) (hn : 2 ≤ n) :
    n ∣ giugaSum n ↔
      (Squarefree n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ∣ (n/p-1) ∧ (p-1) ∣ (n/p-1)) := by
  constructor
  · intro h
    have hloc (p : ℕ) (hp : p.Prime) (hpn : p ∣ n) :
        p ∣ (n/p-1) ∧ (p-1) ∣ (n/p-1) :=
      (residueBlockGiuga n p hn hp hpn).mp (hpn.trans h)
    refine ⟨Nat.squarefree_iff_prime_squarefree.mpr ?_,hloc⟩
    intro p hp hs
    have hpn : p ∣ n := dvd_mul_right p p |>.trans hs
    have hpdiv : p ∣ n/p := (Nat.dvd_div_iff_mul_dvd hpn).mpr hs
    have hpdif := (hloc p hp hpn).1
    have hpos : 1 ≤ n/p := Nat.div_pos (Nat.le_of_dvd (by omega) hpn) hp.pos
    have hone : p ∣ 1 := by
      have hh := Nat.dvd_sub hpdiv hpdif
      rwa [show n/p-(n/p-1) = 1 by omega] at hh
    exact hp.not_dvd_one hone
  · rintro ⟨hSq,h⟩
    exact allPrimeDivisorsDvd hSq (fun p hp hpn => (residueBlockGiuga n p hn hp hpn).mpr (h p hp hpn))

private theorem giugaSumInterval (n : ℕ) (hn : 2 ≤ n) :
    giugaSum n = (∑ k ∈ Icc 1 (n-1),k^(n-1))+1 := by
  have he : range n = insert 0 (Icc 1 (n-1)) := by
    ext k
    simp only [mem_range,mem_insert,mem_Icc]
    omega
  unfold giugaSum
  rw [he,sum_insert (by simp),zero_pow (by omega : n-1 ≠ 0),zero_add,add_comm]

example : 2 ∣ giugaSum 2 := (giugaEquivalence 2 (by decide)).mpr
  ⟨Nat.prime_two.squarefree,fun p hp h => by
    have h2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
    subst p
    decide⟩

/- @end_donor -/

/- @donor: giuga-reciprocal-criterion | A composite squarefree weak Giuga number has prime reciprocal sum at least 1+1/n. -/

private theorem giugaReciprocal (n : ℕ) (hn : 2 ≤ n) (hnp : ¬n.Prime) (hSq : Squarefree n)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ (n/p-1)) :
    1 ≤ (∑ p ∈ n.primeFactors,(p:ℝ)⁻¹)-(n:ℝ)⁻¹ := by
  classical
  let S := ∑ p ∈ n.primeFactors, n/p
  have hn0 : n ≠ 0 := by omega
  have hd (p : ℕ) (hp : p.Prime) (hpn : p ∣ n) : 1 ≤ n/p :=
    Nat.div_pos (Nat.le_of_dvd (by omega) hpn) hp.pos
  have htwo : 2 ≤ S := by
    obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    have hpd := hd p hp hpn
    have hn1 : n/p ≠ 1 := by
      intro he
      have hh := Nat.mul_div_cancel' hpn
      rw [he,mul_one] at hh
      exact hnp (hh ▸ hp)
    have hmember := Nat.mem_primeFactors.mpr ⟨hp,hpn,hn0⟩
    have hu : n/p ≤ S := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmember
    omega
  have hD : n ∣ (S-1) := by
    apply allPrimeDivisorsDvd hSq
    intro p hp hpn
    have hpm : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hpn,hn0⟩
    have hs : (S : ZMod p) = 1 := by
      unfold S
      rw [Nat.cast_sum,Finset.sum_eq_single p]
      · have hc := (ZMod.natCast_eq_zero_iff (n/p-1) p).mpr (h p hp hpn)
        simpa only [Nat.cast_sub (hd p hp hpn),Nat.cast_one,sub_eq_zero] using hc
      · intro q hq hne
        have hq' := Nat.mem_primeFactors.mp hq
        have hc := (Nat.coprime_primes hp hq'.1).mpr hne.symm
        have hmul : p ∣ q*(n/q) := by rwa [Nat.mul_div_cancel' hq'.2.1]
        exact (ZMod.natCast_eq_zero_iff _ _).mpr (hc.dvd_of_dvd_mul_left hmul)
      · exact fun hh => (hh hpm).elim
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub (show 1≤S by omega),Nat.cast_one,hs,sub_self]
  have hN : n ≤ S-1 := Nat.le_of_dvd (by omega) hD
  have hS : (S:ℝ)/(n:ℝ) = ∑ p ∈ n.primeFactors,(p:ℝ)⁻¹ := by
    unfold S
    rw [Nat.cast_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro p hp
    have hpm := Nat.mem_primeFactors.mp hp
    have hmul : (p:ℝ)*(n/p:ℕ) = n := by exact_mod_cast Nat.mul_div_cancel' hpm.2.1
    have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast hn0
    have hpR : (p:ℝ) ≠ 0 := by exact_mod_cast hpm.1.ne_zero
    field_simp [hnR,hpR]
    nlinarith only [hmul]
  rw [← hS, ← one_div, ← sub_div]
  apply (le_div_iff₀ (show 0 < (n:ℝ) by positivity)).mpr
  have hh : (n:ℝ)+1 ≤ S := by exact_mod_cast (show n+1 ≤ S by omega)
  linarith

/- @end_donor -/

private theorem strongGiugaOdd (n : ℕ) (hn : 2 ≤ n) (hnp : ¬n.Prime) (hSq : Squarefree n)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → (p-1) ∣ (n/p-1)) :
    ¬2 ∣ n := by
  intro hd
  have hn_eq := Nat.mul_div_cancel' hd
  have hnd : n/2 ≠ 1 := by
    intro h1
    rw [h1,mul_one] at hn_eq
    exact hnp (hn_eq ▸ Nat.prime_two)
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hnd
  have hpn : p ∣ n := hpd.trans (Nat.div_dvd_of_dvd hd)
  have hp2 : p ≠ 2 := by
    intro he
    subst p
    exact (Nat.squarefree_iff_prime_squarefree.mp hSq 2 Nat.prime_two)
      ((Nat.dvd_div_iff_mul_dvd hd).mp hpd)
  have hpo : Odd p := hp.odd_of_ne_two hp2
  have hpa : 2 ∣ p-1 := by
    obtain ⟨k,hk⟩ := hpo
    exact ⟨k,by omega⟩
  have hqb : 2 ∣ n/p-1 := hpa.trans (h p hp hpn)
  have hq1 : 1 ≤ n/p := Nat.div_pos (Nat.le_of_dvd (by omega) hpn) hp.pos
  have hqo : Odd (n/p) := by
    obtain ⟨k,hk⟩ := hqb
    exact ⟨k,by omega⟩
  have ho : Odd n := by simpa only [Nat.mul_div_cancel' hpn] using hpo.mul hqo
  obtain ⟨a,ha⟩ := ho
  obtain ⟨b,hb⟩ := hd
  omega

private theorem giugaIncompatible (n d p : ℕ) (hn : 4 ≤ n)
    (h : ∀ p ∈ n.primeFactors, p ∣ (n / p - 1) ∧ (p - 1) ∣ (n / p - 1))
    (hd : d.Prime) (hp : p.Prime) (hdn : d ∣ n) (hpn : p ∣ n)
    (hne : d ≠ p) (hcongr : d ∣ p - 1) : False := by
  have hpMem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩
  exact giuga_forbid_other_residue (by omega) hd hp hdn hpn hne (h p hpMem).2 hcongr

private def roundedUp (scale p : ℕ) : ℕ := scale / p + 1

private theorem inv_le_rounded {scale p : ℕ} (hs : 0 < scale) (hp : 0 < p) :
    (p : ℝ)⁻¹ ≤ (roundedUp scale p : ℝ) / scale := by
  have h : scale ≤ roundedUp scale p * p :=
    ((Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (scale / p))).le
  rw [← one_div]
  apply (div_le_div_iff₀ (by exact_mod_cast hp) (by exact_mod_cast hs)).2
  simpa only [one_mul, Nat.cast_mul] using (show (scale : ℝ) ≤
    ((roundedUp scale p * p : ℕ) : ℝ) by exact_mod_cast h)

private def allowedGiuga (r : ℕ) (present absent : List ℕ) (p : ℕ) : Bool :=
  decide (2 < p) && !(absent.contains p) &&
    (present.all fun d => decide (p = d ∨ ¬ d ∣ p - 1)) &&
    FinitePrimeCount.primeTest r p

private def giugaWeight (scale cutoff r : ℕ) (present absent : List ℕ) (p : ℕ) : ℕ :=
  if allowedGiuga r present absent p then roundedUp scale p - roundedUp scale cutoff else 0

private def blockTotal (weight : ℕ → ℕ) (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => blockTotal weight start k + weight (start + k)

private theorem blockTotal_eq (weight : ℕ → ℕ) (start len : ℕ) :
    blockTotal weight start len = ∑ p ∈ Finset.range len, weight (start + p) := by
  induction len with
  | zero => simp [blockTotal]
  | succ k ih => rw [blockTotal, Finset.sum_range_succ, ih]

private theorem blockTotal_append (weight : ℕ → ℕ) (start a b : ℕ) :
    blockTotal weight start (a + b) =
      blockTotal weight start a + blockTotal weight (start + a) b := by
  induction b with
  | zero => simp [blockTotal]
  | succ b ih =>
    change blockTotal weight start (a + b) + weight (start + (a + b)) =
      blockTotal weight start a + (blockTotal weight (start + a) b + weight (start + a + b))
    rw [ih]
    simp only [Nat.add_assoc]

private theorem boundedReciprocalCard (S : Finset ℕ) (scale cutoff r k total : ℕ)
    (present absent : List ℕ) (hs : 0 < scale) (hc : 0 < cutoff)
    (hpos : ∀ p ∈ S, 0 < p)
    (hallowed : ∀ p ∈ S, p < cutoff → allowedGiuga r present absent p = true)
    (hblock : blockTotal (giugaWeight scale cutoff r present absent) 0 cutoff = total)
    (hnum : k * roundedUp scale cutoff + total < scale)
    (hone : 1 ≤ ∑ p ∈ S, (p : ℝ)⁻¹) : k < S.card := by
  let base := roundedUp scale cutoff
  let w := giugaWeight scale cutoff r present absent
  let extra (p : ℕ) := if p < cutoff then w p else 0
  have hle (p : ℕ) (hp : p ∈ S) : (p : ℝ)⁻¹ ≤ ((base + extra p : ℕ) : ℝ) / scale := by
    by_cases h : p < cutoff
    · have hh : roundedUp scale p ≤ base + extra p := by
        simp only [extra, ite_eq_left h, w, giugaWeight, hallowed p hp h, ite_true, base]
        omega
      exact (inv_le_rounded hs (hpos p hp)).trans
        (div_le_div_of_nonneg_right (by exact_mod_cast hh) (by positivity))
    · have hpc : (cutoff : ℝ) ≤ p := by exact_mod_cast Nat.le_of_not_lt h
      have hcR : 0 < (cutoff : ℝ) := by exact_mod_cast hc
      have hcomp : (p : ℝ)⁻¹ ≤ (cutoff : ℝ)⁻¹ := by
        simp only [← one_div]
        exact one_div_le_one_div_of_le hcR hpc
      simpa only [extra, ite_eq_right h, Nat.add_zero] using hcomp.trans (inv_le_rounded hs hc)
  have hextra : ∑ p ∈ S, extra p ≤ total := by
    change (∑ p ∈ S, if p < cutoff then w p else 0) ≤ total
    rw [← Finset.sum_filter]
    have hsub : S.filter (fun p => p < cutoff) ⊆ Finset.range cutoff :=
      fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    have hsum : (∑ p ∈ Finset.range cutoff, w p) = total := by
      simpa only [blockTotal_eq, Nat.zero_add] using hblock
    rw [← hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  by_contra! hcard
  have hnat : (∑ p ∈ S, (base + extra p)) < scale := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    exact (add_le_add (Nat.mul_le_mul_right _ hcard) hextra).trans_lt hnum
  have hreal : (∑ p ∈ S, (p : ℝ)⁻¹) ≤ ((↑(∑ p ∈ S, (base + extra p)) : ℝ)) / scale := by
    rw [Nat.cast_sum, Finset.sum_div]
    exact Finset.sum_le_sum hle
  have hlt : ((↑(∑ p ∈ S, (base + extra p)) : ℝ)) / scale < 1 :=
    (div_lt_one (by exact_mod_cast hs)).2 (by exact_mod_cast hnat)
  exact (not_lt_of_ge hone) (hreal.trans_lt hlt)

private theorem giugaCase (n cutoff r k total scale : ℕ) (present absent : List ℕ)
    (hn : 2 ≤ n) (hnp : ¬ n.Prime) (hsq : Squarefree n)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ (n / p - 1) ∧ (p - 1) ∣ (n / p - 1))
    (hpresent : ∀ d ∈ present, d.Prime ∧ d ∣ n)
    (habsent : ∀ d ∈ absent, ¬ d ∣ n)
    (hsize : cutoff ≤ r * r) (hs : 0 < scale) (hc : 0 < cutoff)
    (hblock : blockTotal (giugaWeight scale cutoff r present absent) 0 cutoff = total)
    (hnum : k * roundedUp scale cutoff + total < scale) : k < n.primeFactors.card := by
  have hn2 := strongGiugaOdd n hn hnp hsq (fun p hp hpn => (h p hp hpn).2)
  have hrecip := giugaReciprocal n hn hnp hsq (fun p hp hpn => (h p hp hpn).1)
  have hone : 1 ≤ ∑ p ∈ n.primeFactors, (p : ℝ)⁻¹ :=
    hrecip.trans (sub_le_self _ (show 0 ≤ (n : ℝ)⁻¹ by positivity))
  refine boundedReciprocalCard _ scale cutoff r k total present absent hs hc
    (fun p hp => (Nat.mem_primeFactors.mp hp).1.pos) ?_ hblock hnum hone
  intro p hp hlt
  obtain ⟨hprime, hdiv, _⟩ := Nat.mem_primeFactors.mp hp
  have h2 : p ≠ 2 := fun he => hn2 (he ▸ hdiv)
  have hlt2 : 2 < p := lt_of_le_of_ne hprime.two_le h2.symm
  have ha : absent.contains p = false := by
    apply Bool.eq_false_iff.mpr
    intro hm
    exact habsent p (List.contains_iff_mem.mp hm) hdiv
  have hd : (present.all fun d => decide (p = d ∨ ¬ d ∣ p - 1)) = true := by
    apply List.all_eq_true.mpr
    intro d hm
    obtain ⟨hdp, hdn⟩ := hpresent d hm
    apply decide_eq_true
    by_cases he : p = d
    · exact Or.inl he
    · exact Or.inr (giuga_forbid_other_residue (by omega) hdp hprime hdn hdiv (Ne.symm he)
        (h p hprime hdiv).2)
  have ht := (FinitePrimeCount.primeTest_iff (hlt.trans_le hsize)).mpr hprime
  simp only [allowedGiuga, decide_eq_true hlt2, ha, Bool.not_false, hd, ht, Bool.and_self]


set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem cutoffScore7 : blockTotal (giugaWeight 100000000 1500 39 [3, 5] [7, 11, 13]) 0 1500 = 86210025 := by
  let w := giugaWeight 100000000 1500 39 [3, 5] [7, 11, 13]
  change blockTotal w 0 1500 = 86210025
  have h0 : blockTotal w 0 100 = 74382906 := by decide +kernel
  have h100 : blockTotal w 100 100 = 4930382 := by decide +kernel
  have e100 : blockTotal w 0 200 = blockTotal w 0 100 + blockTotal w 100 100 :=
    blockTotal_append w 0 100 100
  have s200 : blockTotal w 0 200 = 79313288 := by
    rw [e100, h0, h100]
  have h200 : blockTotal w 200 100 = 2303836 := by decide +kernel
  have e200 : blockTotal w 0 300 = blockTotal w 0 200 + blockTotal w 200 100 :=
    blockTotal_append w 0 200 100
  have s300 : blockTotal w 0 300 = 81617124 := by
    rw [e200, s200, h200]
  have h300 : blockTotal w 300 100 = 1283647 := by decide +kernel
  have e300 : blockTotal w 0 400 = blockTotal w 0 300 + blockTotal w 300 100 :=
    blockTotal_append w 0 300 100
  have s400 : blockTotal w 0 400 = 82900771 := by
    rw [e300, s300, h300]
  have h400 : blockTotal w 400 100 = 776683 := by decide +kernel
  have e400 : blockTotal w 0 500 = blockTotal w 0 400 + blockTotal w 400 100 :=
    blockTotal_append w 0 400 100
  have s500 : blockTotal w 0 500 = 83677454 := by
    rw [e400, s400, h400]
  have h500 : blockTotal w 500 100 = 900775 := by decide +kernel
  have e500 : blockTotal w 0 600 = blockTotal w 0 500 + blockTotal w 500 100 :=
    blockTotal_append w 0 500 100
  have s600 : blockTotal w 0 600 = 84578229 := by
    rw [e500, s500, h500]
  have h600 : blockTotal w 600 100 = 515643 := by decide +kernel
  have e600 : blockTotal w 0 700 = blockTotal w 0 600 + blockTotal w 600 100 :=
    blockTotal_append w 0 600 100
  have s700 : blockTotal w 0 700 = 85093872 := by
    rw [e600, s600, h600]
  have h700 : blockTotal w 700 100 = 261843 := by decide +kernel
  have e700 : blockTotal w 0 800 = blockTotal w 0 700 + blockTotal w 700 100 :=
    blockTotal_append w 0 700 100
  have s800 : blockTotal w 0 800 = 85355715 := by
    rw [e700, s700, h700]
  have h800 : blockTotal w 800 100 = 309019 := by decide +kernel
  have e800 : blockTotal w 0 900 = blockTotal w 0 800 + blockTotal w 800 100 :=
    blockTotal_append w 0 800 100
  have s900 : blockTotal w 0 900 = 85664734 := by
    rw [e800, s800, h800]
  have h900 : blockTotal w 900 100 = 188922 := by decide +kernel
  have e900 : blockTotal w 0 1000 = blockTotal w 0 900 + blockTotal w 900 100 :=
    blockTotal_append w 0 900 100
  have s1000 : blockTotal w 0 1000 = 85853656 := by
    rw [e900, s900, h900]
  have h1000 : blockTotal w 1000 100 = 116672 := by decide +kernel
  have e1000 : blockTotal w 0 1100 = blockTotal w 0 1000 + blockTotal w 1000 100 :=
    blockTotal_append w 0 1000 100
  have s1100 : blockTotal w 0 1100 = 85970328 := by
    rw [e1000, s1000, h1000]
  have h1100 : blockTotal w 1100 100 = 101553 := by decide +kernel
  have e1100 : blockTotal w 0 1200 = blockTotal w 0 1100 + blockTotal w 1100 100 :=
    blockTotal_append w 0 1100 100
  have s1200 : blockTotal w 0 1200 = 86071881 := by
    rw [e1100, s1100, h1100]
  have h1200 : blockTotal w 1200 100 = 91896 := by decide +kernel
  have e1200 : blockTotal w 0 1300 = blockTotal w 0 1200 + blockTotal w 1200 100 :=
    blockTotal_append w 0 1200 100
  have s1300 : blockTotal w 0 1300 = 86163777 := by
    rw [e1200, s1200, h1200]
  have h1300 : blockTotal w 1300 100 = 31647 := by decide +kernel
  have e1300 : blockTotal w 0 1400 = blockTotal w 0 1300 + blockTotal w 1300 100 :=
    blockTotal_append w 0 1300 100
  have s1400 : blockTotal w 0 1400 = 86195424 := by
    rw [e1300, s1300, h1300]
  have h1400 : blockTotal w 1400 100 = 14601 := by decide +kernel
  have e1400 : blockTotal w 0 1500 = blockTotal w 0 1400 + blockTotal w 1400 100 :=
    blockTotal_append w 0 1400 100
  have s1500 : blockTotal w 0 1500 = 86210025 := by
    rw [e1400, s1400, h1400]
  exact s1500

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem cutoffScore13 : blockTotal (giugaWeight 100000000 700 27 [3, 11] [5, 7, 13]) 0 700 = 71380752 := by
  let w := giugaWeight 100000000 700 27 [3, 11] [5, 7, 13]
  change blockTotal w 0 700 = 71380752
  have h0 : blockTotal w 0 100 = 61087958 := by decide +kernel
  have h100 : blockTotal w 100 100 = 6169300 := by decide +kernel
  have e100 : blockTotal w 0 200 = blockTotal w 0 100 + blockTotal w 100 100 :=
    blockTotal_append w 0 100 100
  have s200 : blockTotal w 0 200 = 67257258 := by
    rw [e100, h0, h100]
  have h200 : blockTotal w 200 100 = 2239062 := by decide +kernel
  have e200 : blockTotal w 0 300 = blockTotal w 0 200 + blockTotal w 200 100 :=
    blockTotal_append w 0 200 100
  have s300 : blockTotal w 0 300 = 69496320 := by
    rw [e200, s200, h200]
  have h300 : blockTotal w 300 100 = 864758 := by decide +kernel
  have e300 : blockTotal w 0 400 = blockTotal w 0 300 + blockTotal w 300 100 :=
    blockTotal_append w 0 300 100
  have s400 : blockTotal w 0 400 = 70361078 := by
    rw [e300, s300, h300]
  have h400 : blockTotal w 400 100 = 630472 := by decide +kernel
  have e400 : blockTotal w 0 500 = blockTotal w 0 400 + blockTotal w 400 100 :=
    blockTotal_append w 0 400 100
  have s500 : blockTotal w 0 500 = 70991550 := by
    rw [e400, s400, h400]
  have h500 : blockTotal w 500 100 = 340328 := by decide +kernel
  have e500 : blockTotal w 0 600 = blockTotal w 0 500 + blockTotal w 500 100 :=
    blockTotal_append w 0 500 100
  have s600 : blockTotal w 0 600 = 71331878 := by
    rw [e500, s500, h500]
  have h600 : blockTotal w 600 100 = 48874 := by decide +kernel
  have e600 : blockTotal w 0 700 = blockTotal w 0 600 + blockTotal w 600 100 :=
    blockTotal_append w 0 600 100
  have s700 : blockTotal w 0 700 = 71380752 := by
    rw [e600, s600, h600]
  exact s700

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem cutoffScore15 : blockTotal (giugaWeight 100000000 600 25 [3] [5, 7, 11, 13]) 0 600 = 66472464 := by
  let w := giugaWeight 100000000 600 25 [3] [5, 7, 11, 13]
  change blockTotal w 0 600 = 66472464
  have h0 : blockTotal w 0 100 = 57063714 := by decide +kernel
  have h100 : blockTotal w 100 100 = 5907401 := by decide +kernel
  have e100 : blockTotal w 0 200 = blockTotal w 0 100 + blockTotal w 100 100 :=
    blockTotal_append w 0 100 100
  have s200 : blockTotal w 0 200 = 62971115 := by
    rw [e100, h0, h100]
  have h200 : blockTotal w 200 100 = 2024781 := by decide +kernel
  have e200 : blockTotal w 0 300 = blockTotal w 0 200 + blockTotal w 200 100 :=
    blockTotal_append w 0 200 100
  have s300 : blockTotal w 0 300 = 64995896 := by
    rw [e200, s200, h200]
  have h300 : blockTotal w 300 100 = 838524 := by decide +kernel
  have e300 : blockTotal w 0 400 = blockTotal w 0 300 + blockTotal w 300 100 :=
    blockTotal_append w 0 300 100
  have s400 : blockTotal w 0 400 = 65834420 := by
    rw [e300, s300, h300]
  have h400 : blockTotal w 400 100 = 511997 := by decide +kernel
  have e400 : blockTotal w 0 500 = blockTotal w 0 400 + blockTotal w 400 100 :=
    blockTotal_append w 0 400 100
  have s500 : blockTotal w 0 500 = 66346417 := by
    rw [e400, s400, h400]
  have h500 : blockTotal w 500 100 = 126047 := by decide +kernel
  have e500 : blockTotal w 0 600 = blockTotal w 0 500 + blockTotal w 500 100 :=
    blockTotal_append w 0 500 100
  have s600 : blockTotal w 0 600 = 66472464 := by
    rw [e500, s500, h500]
  exact s600

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem cutoffScore18 : blockTotal (giugaWeight 100000000 2000 45 [5, 7, 13] [3, 11]) 0 2000 = 90015008 := by
  let w := giugaWeight 100000000 2000 45 [5, 7, 13] [3, 11]
  change blockTotal w 0 2000 = 90015008
  have h0 : blockTotal w 0 100 = 69518373 := by decide +kernel
  have h100 : blockTotal w 100 100 = 7713011 := by decide +kernel
  have e100 : blockTotal w 0 200 = blockTotal w 0 100 + blockTotal w 100 100 :=
    blockTotal_append w 0 100 100
  have s200 : blockTotal w 0 200 = 77231384 := by
    rw [e100, h0, h100]
  have h200 : blockTotal w 200 100 = 3451565 := by decide +kernel
  have e200 : blockTotal w 0 300 = blockTotal w 0 200 + blockTotal w 200 100 :=
    blockTotal_append w 0 200 100
  have s300 : blockTotal w 0 300 = 80682949 := by
    rw [e200, s200, h200]
  have h300 : blockTotal w 300 100 = 2538371 := by decide +kernel
  have e300 : blockTotal w 0 400 = blockTotal w 0 300 + blockTotal w 300 100 :=
    blockTotal_append w 0 300 100
  have s400 : blockTotal w 0 400 = 83221320 := by
    rw [e300, s300, h300]
  have h400 : blockTotal w 400 100 = 1539353 := by decide +kernel
  have e400 : blockTotal w 0 500 = blockTotal w 0 400 + blockTotal w 400 100 :=
    blockTotal_append w 0 400 100
  have s500 : blockTotal w 0 500 = 84760673 := by
    rw [e400, s400, h400]
  have h500 : blockTotal w 500 100 = 1181673 := by decide +kernel
  have e500 : blockTotal w 0 600 = blockTotal w 0 500 + blockTotal w 500 100 :=
    blockTotal_append w 0 500 100
  have s600 : blockTotal w 0 600 = 85942346 := by
    rw [e500, s500, h500]
  have h600 : blockTotal w 600 100 = 749056 := by decide +kernel
  have e600 : blockTotal w 0 700 = blockTotal w 0 600 + blockTotal w 600 100 :=
    blockTotal_append w 0 600 100
  have s700 : blockTotal w 0 700 = 86691402 := by
    rw [e600, s600, h600]
  have h700 : blockTotal w 700 100 = 751357 := by decide +kernel
  have e700 : blockTotal w 0 800 = blockTotal w 0 700 + blockTotal w 700 100 :=
    blockTotal_append w 0 700 100
  have s800 : blockTotal w 0 800 = 87442759 := by
    rw [e700, s700, h700]
  have h800 : blockTotal w 800 100 = 611488 := by decide +kernel
  have e800 : blockTotal w 0 900 = blockTotal w 0 800 + blockTotal w 800 100 :=
    blockTotal_append w 0 800 100
  have s900 : blockTotal w 0 900 = 88054247 := by
    rw [e800, s800, h800]
  have h900 : blockTotal w 900 100 = 386687 := by decide +kernel
  have e900 : blockTotal w 0 1000 = blockTotal w 0 900 + blockTotal w 900 100 :=
    blockTotal_append w 0 900 100
  have s1000 : blockTotal w 0 1000 = 88440934 := by
    rw [e900, s900, h900]
  have h1000 : blockTotal w 1000 100 = 406001 := by decide +kernel
  have e1000 : blockTotal w 0 1100 = blockTotal w 0 1000 + blockTotal w 1000 100 :=
    blockTotal_append w 0 1000 100
  have s1100 : blockTotal w 0 1100 = 88846935 := by
    rw [e1000, s1000, h1000]
  have h1100 : blockTotal w 1100 100 = 302774 := by decide +kernel
  have e1100 : blockTotal w 0 1200 = blockTotal w 0 1100 + blockTotal w 1100 100 :=
    blockTotal_append w 0 1100 100
  have s1200 : blockTotal w 0 1200 = 89149709 := by
    rw [e1100, s1100, h1100]
  have h1200 : blockTotal w 1200 100 = 267780 := by decide +kernel
  have e1200 : blockTotal w 0 1300 = blockTotal w 0 1200 + blockTotal w 1200 100 :=
    blockTotal_append w 0 1200 100
  have s1300 : blockTotal w 0 1300 = 89417489 := by
    rw [e1200, s1200, h1200]
  have h1300 : blockTotal w 1300 100 = 96957 := by decide +kernel
  have e1300 : blockTotal w 0 1400 = blockTotal w 0 1300 + blockTotal w 1300 100 :=
    blockTotal_append w 0 1300 100
  have s1400 : blockTotal w 0 1400 = 89514446 := by
    rw [e1300, s1300, h1300]
  have h1400 : blockTotal w 1400 100 = 208456 := by decide +kernel
  have e1400 : blockTotal w 0 1500 = blockTotal w 0 1400 + blockTotal w 1400 100 :=
    blockTotal_append w 0 1400 100
  have s1500 : blockTotal w 0 1500 = 89722902 := by
    rw [e1400, s1400, h1400]
  have h1500 : blockTotal w 1500 100 = 100705 := by decide +kernel
  have e1500 : blockTotal w 0 1600 = blockTotal w 0 1500 + blockTotal w 1500 100 :=
    blockTotal_append w 0 1500 100
  have s1600 : blockTotal w 0 1600 = 89823607 := by
    rw [e1500, s1500, h1500]
  have h1600 : blockTotal w 1600 100 = 115941 := by decide +kernel
  have e1600 : blockTotal w 0 1700 = blockTotal w 0 1600 + blockTotal w 1600 100 :=
    blockTotal_append w 0 1600 100
  have s1700 : blockTotal w 0 1700 = 89939548 := by
    rw [e1600, s1600, h1600]
  have h1700 : blockTotal w 1700 100 = 53053 := by decide +kernel
  have e1700 : blockTotal w 0 1800 = blockTotal w 0 1700 + blockTotal w 1700 100 :=
    blockTotal_append w 0 1700 100
  have s1800 : blockTotal w 0 1800 = 89992601 := by
    rw [e1700, s1700, h1700]
  have h1800 : blockTotal w 1800 100 = 14572 := by decide +kernel
  have e1800 : blockTotal w 0 1900 = blockTotal w 0 1800 + blockTotal w 1800 100 :=
    blockTotal_append w 0 1800 100
  have s1900 : blockTotal w 0 1900 = 90007173 := by
    rw [e1800, s1800, h1800]
  have h1900 : blockTotal w 1900 100 = 7835 := by decide +kernel
  have e1900 : blockTotal w 0 2000 = blockTotal w 0 1900 + blockTotal w 1900 100 :=
    blockTotal_append w 0 1900 100
  have s2000 : blockTotal w 0 2000 = 90015008 := by
    rw [e1900, s1900, h1900]
  exact s2000

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem cutoffScore19 : blockTotal (giugaWeight 100000000 1000 32 [5, 7] [3, 11, 13]) 0 1000 = 79971195 := by
  let w := giugaWeight 100000000 1000 32 [5, 7] [3, 11, 13]
  change blockTotal w 0 1000 = 79971195
  have h0 : blockTotal w 0 100 = 64178680 := by decide +kernel
  have h100 : blockTotal w 100 100 = 7649953 := by decide +kernel
  have e100 : blockTotal w 0 200 = blockTotal w 0 100 + blockTotal w 100 100 :=
    blockTotal_append w 0 100 100
  have s200 : blockTotal w 0 200 = 71828633 := by
    rw [e100, h0, h100]
  have h200 : blockTotal w 200 100 = 2951565 := by decide +kernel
  have e200 : blockTotal w 0 300 = blockTotal w 0 200 + blockTotal w 200 100 :=
    blockTotal_append w 0 200 100
  have s300 : blockTotal w 0 300 = 74780198 := by
    rw [e200, s200, h200]
  have h300 : blockTotal w 300 100 = 2207859 := by decide +kernel
  have e300 : blockTotal w 0 400 = blockTotal w 0 300 + blockTotal w 300 100 :=
    blockTotal_append w 0 300 100
  have s400 : blockTotal w 0 400 = 76988057 := by
    rw [e300, s300, h300]
  have h400 : blockTotal w 400 100 = 1215086 := by decide +kernel
  have e400 : blockTotal w 0 500 = blockTotal w 0 400 + blockTotal w 400 100 :=
    blockTotal_append w 0 400 100
  have s500 : blockTotal w 0 500 = 78203143 := by
    rw [e400, s400, h400]
  have h500 : blockTotal w 500 100 = 798617 := by decide +kernel
  have e500 : blockTotal w 0 600 = blockTotal w 0 500 + blockTotal w 500 100 :=
    blockTotal_append w 0 500 100
  have s600 : blockTotal w 0 600 = 79001760 := by
    rw [e500, s500, h500]
  have h600 : blockTotal w 600 100 = 446766 := by decide +kernel
  have e600 : blockTotal w 0 700 = blockTotal w 0 600 + blockTotal w 600 100 :=
    blockTotal_append w 0 600 100
  have s700 : blockTotal w 0 700 = 79448526 := by
    rw [e600, s600, h600]
  have h700 : blockTotal w 700 100 = 301357 := by decide +kernel
  have e700 : blockTotal w 0 800 = blockTotal w 0 700 + blockTotal w 700 100 :=
    blockTotal_append w 0 700 100
  have s800 : blockTotal w 0 800 = 79749883 := by
    rw [e700, s700, h700]
  have h800 : blockTotal w 800 100 = 177902 := by decide +kernel
  have e800 : blockTotal w 0 900 = blockTotal w 0 800 + blockTotal w 800 100 :=
    blockTotal_append w 0 800 100
  have s900 : blockTotal w 0 900 = 79927785 := by
    rw [e800, s800, h800]
  have h900 : blockTotal w 900 100 = 43410 := by decide +kernel
  have e900 : blockTotal w 0 1000 = blockTotal w 0 900 + blockTotal w 900 100 :=
    blockTotal_append w 0 900 100
  have s1000 : blockTotal w 0 1000 = 79971195 := by
    rw [e900, s900, h900]
  exact s1000

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem cutoffScore22 : blockTotal (giugaWeight 100000000 900 31 [5, 13] [3, 7, 11]) 0 900 = 76825553 := by
  let w := giugaWeight 100000000 900 31 [5, 13] [3, 7, 11]
  change blockTotal w 0 900 = 76825553
  have h0 : blockTotal w 0 100 = 60039850 := by decide +kernel
  have h100 : blockTotal w 100 100 = 8826316 := by decide +kernel
  have e100 : blockTotal w 0 200 = blockTotal w 0 100 + blockTotal w 100 100 :=
    blockTotal_append w 0 100 100
  have s200 : blockTotal w 0 200 = 68866166 := by
    rw [e100, h0, h100]
  have h200 : blockTotal w 200 100 = 3147754 := by decide +kernel
  have e200 : blockTotal w 0 300 = blockTotal w 0 200 + blockTotal w 200 100 :=
    blockTotal_append w 0 200 100
  have s300 : blockTotal w 0 300 = 72013920 := by
    rw [e200, s200, h200]
  have h300 : blockTotal w 300 100 = 2204515 := by decide +kernel
  have e300 : blockTotal w 0 400 = blockTotal w 0 300 + blockTotal w 300 100 :=
    blockTotal_append w 0 300 100
  have s400 : blockTotal w 0 400 = 74218435 := by
    rw [e300, s300, h300]
  have h400 : blockTotal w 400 100 = 1205831 := by decide +kernel
  have e400 : blockTotal w 0 500 = blockTotal w 0 400 + blockTotal w 400 100 :=
    blockTotal_append w 0 400 100
  have s500 : blockTotal w 0 500 = 75424266 := by
    rw [e400, s400, h400]
  have h500 : blockTotal w 500 100 = 631674 := by decide +kernel
  have e500 : blockTotal w 0 600 = blockTotal w 0 500 + blockTotal w 500 100 :=
    blockTotal_append w 0 500 100
  have s600 : blockTotal w 0 600 = 76055940 := by
    rw [e500, s500, h500]
  have h600 : blockTotal w 600 100 = 450353 := by decide +kernel
  have e600 : blockTotal w 0 700 = blockTotal w 0 600 + blockTotal w 600 100 :=
    blockTotal_append w 0 600 100
  have s700 : blockTotal w 0 700 = 76506293 := by
    rw [e600, s600, h600]
  have h700 : blockTotal w 700 100 = 245825 := by decide +kernel
  have e700 : blockTotal w 0 800 = blockTotal w 0 700 + blockTotal w 700 100 :=
    blockTotal_append w 0 700 100
  have s800 : blockTotal w 0 800 = 76752118 := by
    rw [e700, s700, h700]
  have h800 : blockTotal w 800 100 = 73435 := by decide +kernel
  have e800 : blockTotal w 0 900 = blockTotal w 0 800 + blockTotal w 800 100 :=
    blockTotal_append w 0 800 100
  have s900 : blockTotal w 0 900 = 76825553 := by
    rw [e800, s800, h800]
  exact s900

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem cutoffScore23 : blockTotal (giugaWeight 100000000 700 27 [5] [3, 7, 11, 13]) 0 700 = 69979569 := by
  let w := giugaWeight 100000000 700 27 [5] [3, 7, 11, 13]
  change blockTotal w 0 700 = 69979569
  have h0 : blockTotal w 0 100 = 54881110 := by decide +kernel
  have h100 : blockTotal w 100 100 = 8844211 := by decide +kernel
  have e100 : blockTotal w 0 200 = blockTotal w 0 100 + blockTotal w 100 100 :=
    blockTotal_append w 0 100 100
  have s200 : blockTotal w 0 200 = 63725321 := by
    rw [e100, h0, h100]
  have h200 : blockTotal w 200 100 = 2798548 := by decide +kernel
  have e200 : blockTotal w 0 300 = blockTotal w 0 200 + blockTotal w 200 100 :=
    blockTotal_append w 0 200 100
  have s300 : blockTotal w 0 300 = 66523869 := by
    rw [e200, s200, h200]
  have h300 : blockTotal w 300 100 = 1968448 := by decide +kernel
  have e300 : blockTotal w 0 400 = blockTotal w 0 300 + blockTotal w 300 100 :=
    blockTotal_append w 0 300 100
  have s400 : blockTotal w 0 400 = 68492317 := by
    rw [e300, s300, h300]
  have h400 : blockTotal w 400 100 = 939501 := by decide +kernel
  have e400 : blockTotal w 0 500 = blockTotal w 0 400 + blockTotal w 400 100 :=
    blockTotal_append w 0 400 100
  have s500 : blockTotal w 0 500 = 69431818 := by
    rw [e400, s400, h400]
  have h500 : blockTotal w 500 100 = 410005 := by decide +kernel
  have e500 : blockTotal w 0 600 = blockTotal w 0 500 + blockTotal w 500 100 :=
    blockTotal_append w 0 500 100
  have s600 : blockTotal w 0 600 = 69841823 := by
    rw [e500, s500, h500]
  have h600 : blockTotal w 600 100 = 137746 := by decide +kernel
  have e600 : blockTotal w 0 700 = blockTotal w 0 600 + blockTotal w 600 100 :=
    blockTotal_append w 0 600 100
  have s700 : blockTotal w 0 700 = 69979569 := by
    rw [e600, s600, h600]
  exact s700

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem cutoffScore24 : blockTotal (giugaWeight 100000000 800 29 [7, 11, 13] [3, 5]) 0 800 = 73760815 := by
  let w := giugaWeight 100000000 800 29 [7, 11, 13] [3, 5]
  change blockTotal w 0 800 = 73760815
  have h0 : blockTotal w 0 100 = 57899498 := by decide +kernel
  have h100 : blockTotal w 100 100 = 8663895 := by decide +kernel
  have e100 : blockTotal w 0 200 = blockTotal w 0 100 + blockTotal w 100 100 :=
    blockTotal_append w 0 100 100
  have s200 : blockTotal w 0 200 = 66563393 := by
    rw [e100, h0, h100]
  have h200 : blockTotal w 200 100 = 3508911 := by decide +kernel
  have e200 : blockTotal w 0 300 = blockTotal w 0 200 + blockTotal w 200 100 :=
    blockTotal_append w 0 200 100
  have s300 : blockTotal w 0 300 = 70072304 := by
    rw [e200, s200, h200]
  have h300 : blockTotal w 300 100 = 1624739 := by decide +kernel
  have e300 : blockTotal w 0 400 = blockTotal w 0 300 + blockTotal w 300 100 :=
    blockTotal_append w 0 300 100
  have s400 : blockTotal w 0 400 = 71697043 := by
    rw [e300, s300, h300]
  have h400 : blockTotal w 400 100 = 1074003 := by decide +kernel
  have e400 : blockTotal w 0 500 = blockTotal w 0 400 + blockTotal w 400 100 :=
    blockTotal_append w 0 400 100
  have s500 : blockTotal w 0 500 = 72771046 := by
    rw [e400, s400, h400]
  have h500 : blockTotal w 500 100 = 616646 := by decide +kernel
  have e500 : blockTotal w 0 600 = blockTotal w 0 500 + blockTotal w 500 100 :=
    blockTotal_append w 0 500 100
  have s600 : blockTotal w 0 600 = 73387692 := by
    rw [e500, s500, h500]
  have h600 : blockTotal w 600 100 = 294756 := by decide +kernel
  have e600 : blockTotal w 0 700 = blockTotal w 0 600 + blockTotal w 600 100 :=
    blockTotal_append w 0 600 100
  have s700 : blockTotal w 0 700 = 73682448 := by
    rw [e600, s600, h600]
  have h700 : blockTotal w 700 100 = 78367 := by decide +kernel
  have e700 : blockTotal w 0 800 = blockTotal w 0 700 + blockTotal w 700 100 :=
    blockTotal_append w 0 700 100
  have s800 : blockTotal w 0 800 = 73760815 := by
    rw [e700, s700, h700]
  exact s800

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem cutoffScore25 : blockTotal (giugaWeight 100000000 700 27 [7, 11] [3, 5, 13]) 0 700 = 68969881 := by
  let w := giugaWeight 100000000 700 27 [7, 11] [3, 5, 13]
  change blockTotal w 0 700 = 68969881
  have h0 : blockTotal w 0 100 = 52966950 := by decide +kernel
  have h100 : blockTotal w 100 100 = 9510626 := by decide +kernel
  have e100 : blockTotal w 0 200 = blockTotal w 0 100 + blockTotal w 100 100 :=
    blockTotal_append w 0 100 100
  have s200 : blockTotal w 0 200 = 62477576 := by
    rw [e100, h0, h100]
  have h200 : blockTotal w 200 100 = 3276770 := by decide +kernel
  have e200 : blockTotal w 0 300 = blockTotal w 0 200 + blockTotal w 200 100 :=
    blockTotal_append w 0 200 100
  have s300 : blockTotal w 0 300 = 65754346 := by
    rw [e200, s200, h200]
  have h300 : blockTotal w 300 100 = 1622800 := by decide +kernel
  have e300 : blockTotal w 0 400 = blockTotal w 0 300 + blockTotal w 300 100 :=
    blockTotal_append w 0 300 100
  have s400 : blockTotal w 0 400 = 67377146 := by
    rw [e300, s300, h300]
  have h400 : blockTotal w 400 100 = 960452 := by decide +kernel
  have e400 : blockTotal w 0 500 = blockTotal w 0 400 + blockTotal w 400 100 :=
    blockTotal_append w 0 400 100
  have s500 : blockTotal w 0 500 = 68337598 := by
    rw [e400, s400, h400]
  have h500 : blockTotal w 500 100 = 493387 := by decide +kernel
  have e500 : blockTotal w 0 600 = blockTotal w 0 500 + blockTotal w 500 100 :=
    blockTotal_append w 0 500 100
  have s600 : blockTotal w 0 600 = 68830985 := by
    rw [e500, s500, h500]
  have h600 : blockTotal w 600 100 = 138896 := by decide +kernel
  have e600 : blockTotal w 0 700 = blockTotal w 0 600 + blockTotal w 600 100 :=
    blockTotal_append w 0 600 100
  have s700 : blockTotal w 0 700 = 68969881 := by
    rw [e600, s600, h600]
  exact s700

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem cutoffScore26 : blockTotal (giugaWeight 100000000 700 27 [7, 13] [3, 5, 11]) 0 700 = 70663814 := by
  let w := giugaWeight 100000000 700 27 [7, 13] [3, 5, 11]
  change blockTotal w 0 700 = 70663814
  have h0 : blockTotal w 0 100 = 55236835 := by decide +kernel
  have h100 : blockTotal w 100 100 = 8755695 := by decide +kernel
  have e100 : blockTotal w 0 200 = blockTotal w 0 100 + blockTotal w 100 100 :=
    blockTotal_append w 0 100 100
  have s200 : blockTotal w 0 200 = 63992530 := by
    rw [e100, h0, h100]
  have h200 : blockTotal w 200 100 = 3276770 := by decide +kernel
  have e200 : blockTotal w 0 300 = blockTotal w 0 200 + blockTotal w 200 100 :=
    blockTotal_append w 0 200 100
  have s300 : blockTotal w 0 300 = 67269300 := by
    rw [e200, s200, h200]
  have h300 : blockTotal w 300 100 = 1854887 := by decide +kernel
  have e300 : blockTotal w 0 400 = blockTotal w 0 300 + blockTotal w 300 100 :=
    blockTotal_append w 0 300 100
  have s400 : blockTotal w 0 400 = 69124187 := by
    rw [e300, s300, h300]
  have h400 : blockTotal w 400 100 = 973382 := by decide +kernel
  have e400 : blockTotal w 0 500 = blockTotal w 0 400 + blockTotal w 400 100 :=
    blockTotal_append w 0 400 100
  have s500 : blockTotal w 0 500 = 70097569 := by
    rw [e400, s400, h400]
  have h500 : blockTotal w 500 100 = 420219 := by decide +kernel
  have e500 : blockTotal w 0 600 = blockTotal w 0 500 + blockTotal w 500 100 :=
    blockTotal_append w 0 500 100
  have s600 : blockTotal w 0 600 = 70517788 := by
    rw [e500, s500, h500]
  have h600 : blockTotal w 600 100 = 146026 := by decide +kernel
  have e600 : blockTotal w 0 700 = blockTotal w 0 600 + blockTotal w 600 100 :=
    blockTotal_append w 0 600 100
  have s700 : blockTotal w 0 700 = 70663814 := by
    rw [e600, s600, h600]
  exact s700

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem cutoffScore27 : blockTotal (giugaWeight 100000000 600 25 [7] [3, 5, 11, 13]) 0 600 = 65187307 := by
  let w := giugaWeight 100000000 600 25 [7] [3, 5, 11, 13]
  change blockTotal w 0 600 = 65187307
  have h0 : blockTotal w 0 100 = 50149532 := by decide +kernel
  have h100 : blockTotal w 100 100 = 9441719 := by decide +kernel
  have e100 : blockTotal w 0 200 = blockTotal w 0 100 + blockTotal w 100 100 :=
    blockTotal_append w 0 100 100
  have s200 : blockTotal w 0 200 = 59591251 := by
    rw [e100, h0, h100]
  have h200 : blockTotal w 200 100 = 2967253 := by decide +kernel
  have e200 : blockTotal w 0 300 = blockTotal w 0 200 + blockTotal w 200 100 :=
    blockTotal_append w 0 200 100
  have s300 : blockTotal w 0 300 = 62558504 := by
    rw [e200, s200, h200]
  have h300 : blockTotal w 300 100 = 1698192 := by decide +kernel
  have e300 : blockTotal w 0 400 = blockTotal w 0 300 + blockTotal w 300 100 :=
    blockTotal_append w 0 300 100
  have s400 : blockTotal w 0 400 = 64256696 := by
    rw [e300, s300, h300]
  have h400 : blockTotal w 400 100 = 746741 := by decide +kernel
  have e400 : blockTotal w 0 500 = blockTotal w 0 400 + blockTotal w 400 100 :=
    blockTotal_append w 0 400 100
  have s500 : blockTotal w 0 500 = 65003437 := by
    rw [e400, s400, h400]
  have h500 : blockTotal w 500 100 = 183870 := by decide +kernel
  have e500 : blockTotal w 0 600 = blockTotal w 0 500 + blockTotal w 500 100 :=
    blockTotal_append w 0 500 100
  have s600 : blockTotal w 0 600 = 65187307 := by
    rw [e500, s500, h500]
  exact s600

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem cutoffScore28 : blockTotal (giugaWeight 100000000 600 25 [11, 13] [3, 5, 7]) 0 600 = 65687024 := by
  let w := giugaWeight 100000000 600 25 [11, 13] [3, 5, 7]
  change blockTotal w 0 600 = 65687024
  have h0 : blockTotal w 0 100 = 49879434 := by decide +kernel
  have h100 : blockTotal w 100 100 = 9718877 := by decide +kernel
  have e100 : blockTotal w 0 200 = blockTotal w 0 100 + blockTotal w 100 100 :=
    blockTotal_append w 0 100 100
  have s200 : blockTotal w 0 200 = 59598311 := by
    rw [e100, h0, h100]
  have h200 : blockTotal w 200 100 = 3715469 := by decide +kernel
  have e200 : blockTotal w 0 300 = blockTotal w 0 200 + blockTotal w 200 100 :=
    blockTotal_append w 0 200 100
  have s300 : blockTotal w 0 300 = 63313780 := by
    rw [e200, s200, h200]
  have h300 : blockTotal w 300 100 = 1435334 := by decide +kernel
  have e300 : blockTotal w 0 400 = blockTotal w 0 300 + blockTotal w 300 100 :=
    blockTotal_append w 0 300 100
  have s400 : blockTotal w 0 400 = 64749114 := by
    rw [e300, s300, h300]
  have h400 : blockTotal w 400 100 = 779590 := by decide +kernel
  have e400 : blockTotal w 0 500 = blockTotal w 0 400 + blockTotal w 400 100 :=
    blockTotal_append w 0 400 100
  have s500 : blockTotal w 0 500 = 65528704 := by
    rw [e400, s400, h400]
  have h500 : blockTotal w 500 100 = 158320 := by decide +kernel
  have e500 : blockTotal w 0 600 = blockTotal w 0 500 + blockTotal w 500 100 :=
    blockTotal_append w 0 500 100
  have s600 : blockTotal w 0 600 = 65687024 := by
    rw [e500, s500, h500]
  exact s600

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem cutoffScore29 : blockTotal (giugaWeight 100000000 500 23 [11] [3, 5, 7, 13]) 0 500 = 59401148 := by
  let w := giugaWeight 100000000 500 23 [11] [3, 5, 7, 13]
  change blockTotal w 0 500 = 59401148
  have h0 : blockTotal w 0 100 = 44606397 := by decide +kernel
  have h100 : blockTotal w 100 100 = 10119165 := by decide +kernel
  have e100 : blockTotal w 0 200 = blockTotal w 0 100 + blockTotal w 100 100 :=
    blockTotal_append w 0 100 100
  have s200 : blockTotal w 0 200 = 54725562 := by
    rw [e100, h0, h100]
  have h200 : blockTotal w 200 100 = 3182125 := by decide +kernel
  have e200 : blockTotal w 0 300 = blockTotal w 0 200 + blockTotal w 200 100 :=
    blockTotal_append w 0 200 100
  have s300 : blockTotal w 0 300 = 57907687 := by
    rw [e200, s200, h200]
  have h300 : blockTotal w 300 100 = 1154814 := by decide +kernel
  have e300 : blockTotal w 0 400 = blockTotal w 0 300 + blockTotal w 300 100 :=
    blockTotal_append w 0 300 100
  have s400 : blockTotal w 0 400 = 59062501 := by
    rw [e300, s300, h300]
  have h400 : blockTotal w 400 100 = 338647 := by decide +kernel
  have e400 : blockTotal w 0 500 = blockTotal w 0 400 + blockTotal w 400 100 :=
    blockTotal_append w 0 400 100
  have s500 : blockTotal w 0 500 = 59401148 := by
    rw [e400, s400, h400]
  exact s500

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem cutoffScore30 : blockTotal (giugaWeight 100000000 600 25 [13] [3, 5, 7, 11]) 0 600 = 64021191 := by
  let w := giugaWeight 100000000 600 25 [13] [3, 5, 7, 11]
  change blockTotal w 0 600 = 64021191
  have h0 : blockTotal w 0 100 = 47419151 := by decide +kernel
  have h100 : blockTotal w 100 100 = 10054723 := by decide +kernel
  have e100 : blockTotal w 0 200 = blockTotal w 0 100 + blockTotal w 100 100 :=
    blockTotal_append w 0 100 100
  have s200 : blockTotal w 0 200 = 57473874 := by
    rw [e100, h0, h100]
  have h200 : blockTotal w 200 100 = 3715469 := by decide +kernel
  have e200 : blockTotal w 0 300 = blockTotal w 0 200 + blockTotal w 200 100 :=
    blockTotal_append w 0 200 100
  have s300 : blockTotal w 0 300 = 61189343 := by
    rw [e200, s200, h200]
  have h300 : blockTotal w 300 100 = 1772625 := by decide +kernel
  have e300 : blockTotal w 0 400 = blockTotal w 0 300 + blockTotal w 300 100 :=
    blockTotal_append w 0 300 100
  have s400 : blockTotal w 0 400 = 62961968 := by
    rw [e300, s300, h300]
  have h400 : blockTotal w 400 100 = 900903 := by decide +kernel
  have e400 : blockTotal w 0 500 = blockTotal w 0 400 + blockTotal w 400 100 :=
    blockTotal_append w 0 400 100
  have s500 : blockTotal w 0 500 = 63862871 := by
    rw [e400, s400, h400]
  have h500 : blockTotal w 500 100 = 158320 := by decide +kernel
  have e500 : blockTotal w 0 600 = blockTotal w 0 500 + blockTotal w 500 100 :=
    blockTotal_append w 0 500 100
  have s600 : blockTotal w 0 600 = 64021191 := by
    rw [e500, s500, h500]
  exact s600

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem cutoffScore31 : blockTotal (giugaWeight 100000000 500 23 [] [3, 5, 7, 11, 13]) 0 500 = 57468643 := by
  let w := giugaWeight 100000000 500 23 [] [3, 5, 7, 11, 13]
  change blockTotal w 0 500 = 57468643
  have h0 : blockTotal w 0 100 = 42079446 := by decide +kernel
  have h100 : blockTotal w 100 100 = 10421677 := by decide +kernel
  have e100 : blockTotal w 0 200 = blockTotal w 0 100 + blockTotal w 100 100 :=
    blockTotal_append w 0 100 100
  have s200 : blockTotal w 0 200 = 52501123 := by
    rw [e100, h0, h100]
  have h200 : blockTotal w 200 100 = 3182125 := by decide +kernel
  have e200 : blockTotal w 0 300 = blockTotal w 0 200 + blockTotal w 200 100 :=
    blockTotal_append w 0 200 100
  have s300 : blockTotal w 0 300 = 55683248 := by
    rw [e200, s200, h200]
  have h300 : blockTotal w 300 100 = 1392103 := by decide +kernel
  have e300 : blockTotal w 0 400 = blockTotal w 0 300 + blockTotal w 300 100 :=
    blockTotal_append w 0 300 100
  have s400 : blockTotal w 0 400 = 57075351 := by
    rw [e300, s300, h300]
  have h400 : blockTotal w 400 100 = 393292 := by decide +kernel
  have e400 : blockTotal w 0 500 = blockTotal w 0 400 + blockTotal w 400 100 :=
    blockTotal_append w 0 400 100
  have s500 : blockTotal w 0 500 = 57468643 := by
    rw [e400, s400, h400]
  exact s500

set_option maxHeartbeats 800000 in
private theorem giugaMask7 (n : ℕ) (hn : 4 ≤ n) (hnp : ¬ n.Prime) (hsq : Squarefree n)
    (h : ∀ p ∈ n.primeFactors, p ∣ (n / p - 1) ∧ (p - 1) ∣ (n / p - 1))
    (h3 :   3 ∣ n) (h5 :   5 ∣ n) (h7 : ¬ 7 ∣ n) (h11 : ¬ 11 ∣ n) (h13 : ¬ 13 ∣ n) : 199 < n.primeFactors.card := by
  refine giugaCase n 1500 39 199 86210025 100000000 [3, 5] [7, 11, 13]
    (by omega) hnp hsq (fun p hp hpn => h p (Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩))
    ?_ ?_ (by decide) (by decide) (by decide) cutoffScore7 (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact ⟨by norm_num, h3⟩
    · exact ⟨by norm_num, h5⟩
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact h7
    · exact h11
    · exact h13

set_option maxHeartbeats 800000 in
private theorem giugaMask13 (n : ℕ) (hn : 4 ≤ n) (hnp : ¬ n.Prime) (hsq : Squarefree n)
    (h : ∀ p ∈ n.primeFactors, p ∣ (n / p - 1) ∧ (p - 1) ∣ (n / p - 1))
    (h3 :   3 ∣ n) (h5 : ¬ 5 ∣ n) (h7 : ¬ 7 ∣ n) (h11 :   11 ∣ n) (h13 : ¬ 13 ∣ n) : 199 < n.primeFactors.card := by
  refine giugaCase n 700 27 199 71380752 100000000 [3, 11] [5, 7, 13]
    (by omega) hnp hsq (fun p hp hpn => h p (Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩))
    ?_ ?_ (by decide) (by decide) (by decide) cutoffScore13 (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact ⟨by norm_num, h3⟩
    · exact ⟨by norm_num, h11⟩
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact h5
    · exact h7
    · exact h13

set_option maxHeartbeats 800000 in
private theorem giugaMask15 (n : ℕ) (hn : 4 ≤ n) (hnp : ¬ n.Prime) (hsq : Squarefree n)
    (h : ∀ p ∈ n.primeFactors, p ∣ (n / p - 1) ∧ (p - 1) ∣ (n / p - 1))
    (h3 :   3 ∣ n) (h5 : ¬ 5 ∣ n) (h7 : ¬ 7 ∣ n) (h11 : ¬ 11 ∣ n) (h13 : ¬ 13 ∣ n) : 199 < n.primeFactors.card := by
  refine giugaCase n 600 25 199 66472464 100000000 [3] [5, 7, 11, 13]
    (by omega) hnp hsq (fun p hp hpn => h p (Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩))
    ?_ ?_ (by decide) (by decide) (by decide) cutoffScore15 (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    subst d
    exact ⟨by norm_num, h3⟩
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact h5
    · exact h7
    · exact h11
    · exact h13

set_option maxHeartbeats 800000 in
private theorem giugaMask18 (n : ℕ) (hn : 4 ≤ n) (hnp : ¬ n.Prime) (hsq : Squarefree n)
    (h : ∀ p ∈ n.primeFactors, p ∣ (n / p - 1) ∧ (p - 1) ∣ (n / p - 1))
    (h3 : ¬ 3 ∣ n) (h5 :   5 ∣ n) (h7 :   7 ∣ n) (h11 : ¬ 11 ∣ n) (h13 :   13 ∣ n) : 199 < n.primeFactors.card := by
  refine giugaCase n 2000 45 199 90015008 100000000 [5, 7, 13] [3, 11]
    (by omega) hnp hsq (fun p hp hpn => h p (Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩))
    ?_ ?_ (by decide) (by decide) (by decide) cutoffScore18 (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact ⟨by norm_num, h5⟩
    · exact ⟨by norm_num, h7⟩
    · exact ⟨by norm_num, h13⟩
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact h3
    · exact h11

set_option maxHeartbeats 800000 in
private theorem giugaMask19 (n : ℕ) (hn : 4 ≤ n) (hnp : ¬ n.Prime) (hsq : Squarefree n)
    (h : ∀ p ∈ n.primeFactors, p ∣ (n / p - 1) ∧ (p - 1) ∣ (n / p - 1))
    (h3 : ¬ 3 ∣ n) (h5 :   5 ∣ n) (h7 :   7 ∣ n) (h11 : ¬ 11 ∣ n) (h13 : ¬ 13 ∣ n) : 199 < n.primeFactors.card := by
  refine giugaCase n 1000 32 199 79971195 100000000 [5, 7] [3, 11, 13]
    (by omega) hnp hsq (fun p hp hpn => h p (Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩))
    ?_ ?_ (by decide) (by decide) (by decide) cutoffScore19 (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact ⟨by norm_num, h5⟩
    · exact ⟨by norm_num, h7⟩
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact h3
    · exact h11
    · exact h13

set_option maxHeartbeats 800000 in
private theorem giugaMask22 (n : ℕ) (hn : 4 ≤ n) (hnp : ¬ n.Prime) (hsq : Squarefree n)
    (h : ∀ p ∈ n.primeFactors, p ∣ (n / p - 1) ∧ (p - 1) ∣ (n / p - 1))
    (h3 : ¬ 3 ∣ n) (h5 :   5 ∣ n) (h7 : ¬ 7 ∣ n) (h11 : ¬ 11 ∣ n) (h13 :   13 ∣ n) : 199 < n.primeFactors.card := by
  refine giugaCase n 900 31 199 76825553 100000000 [5, 13] [3, 7, 11]
    (by omega) hnp hsq (fun p hp hpn => h p (Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩))
    ?_ ?_ (by decide) (by decide) (by decide) cutoffScore22 (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact ⟨by norm_num, h5⟩
    · exact ⟨by norm_num, h13⟩
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact h3
    · exact h7
    · exact h11

set_option maxHeartbeats 800000 in
private theorem giugaMask23 (n : ℕ) (hn : 4 ≤ n) (hnp : ¬ n.Prime) (hsq : Squarefree n)
    (h : ∀ p ∈ n.primeFactors, p ∣ (n / p - 1) ∧ (p - 1) ∣ (n / p - 1))
    (h3 : ¬ 3 ∣ n) (h5 :   5 ∣ n) (h7 : ¬ 7 ∣ n) (h11 : ¬ 11 ∣ n) (h13 : ¬ 13 ∣ n) : 199 < n.primeFactors.card := by
  refine giugaCase n 700 27 199 69979569 100000000 [5] [3, 7, 11, 13]
    (by omega) hnp hsq (fun p hp hpn => h p (Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩))
    ?_ ?_ (by decide) (by decide) (by decide) cutoffScore23 (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    subst d
    exact ⟨by norm_num, h5⟩
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact h3
    · exact h7
    · exact h11
    · exact h13

set_option maxHeartbeats 800000 in
private theorem giugaMask24 (n : ℕ) (hn : 4 ≤ n) (hnp : ¬ n.Prime) (hsq : Squarefree n)
    (h : ∀ p ∈ n.primeFactors, p ∣ (n / p - 1) ∧ (p - 1) ∣ (n / p - 1))
    (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n) (h7 :   7 ∣ n) (h11 :   11 ∣ n) (h13 :   13 ∣ n) : 199 < n.primeFactors.card := by
  refine giugaCase n 800 29 199 73760815 100000000 [7, 11, 13] [3, 5]
    (by omega) hnp hsq (fun p hp hpn => h p (Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩))
    ?_ ?_ (by decide) (by decide) (by decide) cutoffScore24 (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact ⟨by norm_num, h7⟩
    · exact ⟨by norm_num, h11⟩
    · exact ⟨by norm_num, h13⟩
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact h3
    · exact h5

set_option maxHeartbeats 800000 in
private theorem giugaMask25 (n : ℕ) (hn : 4 ≤ n) (hnp : ¬ n.Prime) (hsq : Squarefree n)
    (h : ∀ p ∈ n.primeFactors, p ∣ (n / p - 1) ∧ (p - 1) ∣ (n / p - 1))
    (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n) (h7 :   7 ∣ n) (h11 :   11 ∣ n) (h13 : ¬ 13 ∣ n) : 199 < n.primeFactors.card := by
  refine giugaCase n 700 27 199 68969881 100000000 [7, 11] [3, 5, 13]
    (by omega) hnp hsq (fun p hp hpn => h p (Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩))
    ?_ ?_ (by decide) (by decide) (by decide) cutoffScore25 (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact ⟨by norm_num, h7⟩
    · exact ⟨by norm_num, h11⟩
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact h3
    · exact h5
    · exact h13

set_option maxHeartbeats 800000 in
private theorem giugaMask26 (n : ℕ) (hn : 4 ≤ n) (hnp : ¬ n.Prime) (hsq : Squarefree n)
    (h : ∀ p ∈ n.primeFactors, p ∣ (n / p - 1) ∧ (p - 1) ∣ (n / p - 1))
    (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n) (h7 :   7 ∣ n) (h11 : ¬ 11 ∣ n) (h13 :   13 ∣ n) : 199 < n.primeFactors.card := by
  refine giugaCase n 700 27 199 70663814 100000000 [7, 13] [3, 5, 11]
    (by omega) hnp hsq (fun p hp hpn => h p (Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩))
    ?_ ?_ (by decide) (by decide) (by decide) cutoffScore26 (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact ⟨by norm_num, h7⟩
    · exact ⟨by norm_num, h13⟩
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact h3
    · exact h5
    · exact h11

set_option maxHeartbeats 800000 in
private theorem giugaMask27 (n : ℕ) (hn : 4 ≤ n) (hnp : ¬ n.Prime) (hsq : Squarefree n)
    (h : ∀ p ∈ n.primeFactors, p ∣ (n / p - 1) ∧ (p - 1) ∣ (n / p - 1))
    (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n) (h7 :   7 ∣ n) (h11 : ¬ 11 ∣ n) (h13 : ¬ 13 ∣ n) : 199 < n.primeFactors.card := by
  refine giugaCase n 600 25 199 65187307 100000000 [7] [3, 5, 11, 13]
    (by omega) hnp hsq (fun p hp hpn => h p (Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩))
    ?_ ?_ (by decide) (by decide) (by decide) cutoffScore27 (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    subst d
    exact ⟨by norm_num, h7⟩
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact h3
    · exact h5
    · exact h11
    · exact h13

set_option maxHeartbeats 800000 in
private theorem giugaMask28 (n : ℕ) (hn : 4 ≤ n) (hnp : ¬ n.Prime) (hsq : Squarefree n)
    (h : ∀ p ∈ n.primeFactors, p ∣ (n / p - 1) ∧ (p - 1) ∣ (n / p - 1))
    (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n) (h7 : ¬ 7 ∣ n) (h11 :   11 ∣ n) (h13 :   13 ∣ n) : 199 < n.primeFactors.card := by
  refine giugaCase n 600 25 199 65687024 100000000 [11, 13] [3, 5, 7]
    (by omega) hnp hsq (fun p hp hpn => h p (Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩))
    ?_ ?_ (by decide) (by decide) (by decide) cutoffScore28 (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact ⟨by norm_num, h11⟩
    · exact ⟨by norm_num, h13⟩
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact h3
    · exact h5
    · exact h7

set_option maxHeartbeats 800000 in
private theorem giugaMask29 (n : ℕ) (hn : 4 ≤ n) (hnp : ¬ n.Prime) (hsq : Squarefree n)
    (h : ∀ p ∈ n.primeFactors, p ∣ (n / p - 1) ∧ (p - 1) ∣ (n / p - 1))
    (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n) (h7 : ¬ 7 ∣ n) (h11 :   11 ∣ n) (h13 : ¬ 13 ∣ n) : 199 < n.primeFactors.card := by
  refine giugaCase n 500 23 199 59401148 100000000 [11] [3, 5, 7, 13]
    (by omega) hnp hsq (fun p hp hpn => h p (Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩))
    ?_ ?_ (by decide) (by decide) (by decide) cutoffScore29 (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    subst d
    exact ⟨by norm_num, h11⟩
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact h3
    · exact h5
    · exact h7
    · exact h13

set_option maxHeartbeats 800000 in
private theorem giugaMask30 (n : ℕ) (hn : 4 ≤ n) (hnp : ¬ n.Prime) (hsq : Squarefree n)
    (h : ∀ p ∈ n.primeFactors, p ∣ (n / p - 1) ∧ (p - 1) ∣ (n / p - 1))
    (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n) (h7 : ¬ 7 ∣ n) (h11 : ¬ 11 ∣ n) (h13 :   13 ∣ n) : 199 < n.primeFactors.card := by
  refine giugaCase n 600 25 199 64021191 100000000 [13] [3, 5, 7, 11]
    (by omega) hnp hsq (fun p hp hpn => h p (Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩))
    ?_ ?_ (by decide) (by decide) (by decide) cutoffScore30 (by decide)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    subst d
    exact ⟨by norm_num, h13⟩
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact h3
    · exact h5
    · exact h7
    · exact h11

set_option maxHeartbeats 800000 in
private theorem giugaMask31 (n : ℕ) (hn : 4 ≤ n) (hnp : ¬ n.Prime) (hsq : Squarefree n)
    (h : ∀ p ∈ n.primeFactors, p ∣ (n / p - 1) ∧ (p - 1) ∣ (n / p - 1))
    (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n) (h7 : ¬ 7 ∣ n) (h11 : ¬ 11 ∣ n) (h13 : ¬ 13 ∣ n) : 199 < n.primeFactors.card := by
  refine giugaCase n 500 23 199 57468643 100000000 [] [3, 5, 7, 11, 13]
    (by omega) hnp hsq (fun p hp hpn => h p (Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩))
    ?_ ?_ (by decide) (by decide) (by decide) cutoffScore31 (by decide)
  · simp
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact h3
    · exact h5
    · exact h7
    · exact h11
    · exact h13

set_option maxHeartbeats 800000 in
private theorem giugaSplitPPPP (n : ℕ) (hn : 4 ≤ n)
    (hnp : ¬ n.Prime) (hsq : Squarefree n)
    (h : ∀ p ∈ n.primeFactors, p ∣ (n / p - 1) ∧ (p - 1) ∣ (n / p - 1))
    (h3 :   3 ∣ n) (h5 :   5 ∣ n) (h7 :   7 ∣ n) (h11 :   11 ∣ n) : 199 < n.primeFactors.card := by
  by_cases h13 : 13 ∣ n
  · exact False.elim (giugaIncompatible n 3 7 hn h
      (by decide) (by decide) h3 h7 (by decide) (by decide))
  · exact False.elim (giugaIncompatible n 3 7 hn h
      (by decide) (by decide) h3 h7 (by decide) (by decide))

set_option maxHeartbeats 800000 in
private theorem giugaSplitPPPA (n : ℕ) (hn : 4 ≤ n)
    (hnp : ¬ n.Prime) (hsq : Squarefree n)
    (h : ∀ p ∈ n.primeFactors, p ∣ (n / p - 1) ∧ (p - 1) ∣ (n / p - 1))
    (h3 :   3 ∣ n) (h5 :   5 ∣ n) (h7 :   7 ∣ n) (h11 : ¬ 11 ∣ n) : 199 < n.primeFactors.card := by
  by_cases h13 : 13 ∣ n
  · exact False.elim (giugaIncompatible n 3 7 hn h
      (by decide) (by decide) h3 h7 (by decide) (by decide))
  · exact False.elim (giugaIncompatible n 3 7 hn h
      (by decide) (by decide) h3 h7 (by decide) (by decide))

set_option maxHeartbeats 800000 in
private theorem giugaSplitPPAP (n : ℕ) (hn : 4 ≤ n)
    (hnp : ¬ n.Prime) (hsq : Squarefree n)
    (h : ∀ p ∈ n.primeFactors, p ∣ (n / p - 1) ∧ (p - 1) ∣ (n / p - 1))
    (h3 :   3 ∣ n) (h5 :   5 ∣ n) (h7 : ¬ 7 ∣ n) (h11 :   11 ∣ n) : 199 < n.primeFactors.card := by
  by_cases h13 : 13 ∣ n
  · exact False.elim (giugaIncompatible n 5 11 hn h
      (by decide) (by decide) h5 h11 (by decide) (by decide))
  · exact False.elim (giugaIncompatible n 5 11 hn h
      (by decide) (by decide) h5 h11 (by decide) (by decide))

set_option maxHeartbeats 800000 in
private theorem giugaSplitPPAA (n : ℕ) (hn : 4 ≤ n)
    (hnp : ¬ n.Prime) (hsq : Squarefree n)
    (h : ∀ p ∈ n.primeFactors, p ∣ (n / p - 1) ∧ (p - 1) ∣ (n / p - 1))
    (h3 :   3 ∣ n) (h5 :   5 ∣ n) (h7 : ¬ 7 ∣ n) (h11 : ¬ 11 ∣ n) : 199 < n.primeFactors.card := by
  by_cases h13 : 13 ∣ n
  · exact False.elim (giugaIncompatible n 3 13 hn h
      (by decide) (by decide) h3 h13 (by decide) (by decide))
  · exact giugaMask7 n hn hnp hsq h h3 h5 h7 h11 h13

set_option maxHeartbeats 800000 in
private theorem giugaSplitPAPP (n : ℕ) (hn : 4 ≤ n)
    (hnp : ¬ n.Prime) (hsq : Squarefree n)
    (h : ∀ p ∈ n.primeFactors, p ∣ (n / p - 1) ∧ (p - 1) ∣ (n / p - 1))
    (h3 :   3 ∣ n) (h5 : ¬ 5 ∣ n) (h7 :   7 ∣ n) (h11 :   11 ∣ n) : 199 < n.primeFactors.card := by
  by_cases h13 : 13 ∣ n
  · exact False.elim (giugaIncompatible n 3 7 hn h
      (by decide) (by decide) h3 h7 (by decide) (by decide))
  · exact False.elim (giugaIncompatible n 3 7 hn h
      (by decide) (by decide) h3 h7 (by decide) (by decide))

set_option maxHeartbeats 800000 in
private theorem giugaSplitPAPA (n : ℕ) (hn : 4 ≤ n)
    (hnp : ¬ n.Prime) (hsq : Squarefree n)
    (h : ∀ p ∈ n.primeFactors, p ∣ (n / p - 1) ∧ (p - 1) ∣ (n / p - 1))
    (h3 :   3 ∣ n) (h5 : ¬ 5 ∣ n) (h7 :   7 ∣ n) (h11 : ¬ 11 ∣ n) : 199 < n.primeFactors.card := by
  by_cases h13 : 13 ∣ n
  · exact False.elim (giugaIncompatible n 3 7 hn h
      (by decide) (by decide) h3 h7 (by decide) (by decide))
  · exact False.elim (giugaIncompatible n 3 7 hn h
      (by decide) (by decide) h3 h7 (by decide) (by decide))

set_option maxHeartbeats 800000 in
private theorem giugaSplitPAAP (n : ℕ) (hn : 4 ≤ n)
    (hnp : ¬ n.Prime) (hsq : Squarefree n)
    (h : ∀ p ∈ n.primeFactors, p ∣ (n / p - 1) ∧ (p - 1) ∣ (n / p - 1))
    (h3 :   3 ∣ n) (h5 : ¬ 5 ∣ n) (h7 : ¬ 7 ∣ n) (h11 :   11 ∣ n) : 199 < n.primeFactors.card := by
  by_cases h13 : 13 ∣ n
  · exact False.elim (giugaIncompatible n 3 13 hn h
      (by decide) (by decide) h3 h13 (by decide) (by decide))
  · exact giugaMask13 n hn hnp hsq h h3 h5 h7 h11 h13

set_option maxHeartbeats 800000 in
private theorem giugaSplitPAAA (n : ℕ) (hn : 4 ≤ n)
    (hnp : ¬ n.Prime) (hsq : Squarefree n)
    (h : ∀ p ∈ n.primeFactors, p ∣ (n / p - 1) ∧ (p - 1) ∣ (n / p - 1))
    (h3 :   3 ∣ n) (h5 : ¬ 5 ∣ n) (h7 : ¬ 7 ∣ n) (h11 : ¬ 11 ∣ n) : 199 < n.primeFactors.card := by
  by_cases h13 : 13 ∣ n
  · exact False.elim (giugaIncompatible n 3 13 hn h
      (by decide) (by decide) h3 h13 (by decide) (by decide))
  · exact giugaMask15 n hn hnp hsq h h3 h5 h7 h11 h13

set_option maxHeartbeats 800000 in
private theorem giugaSplitAPPP (n : ℕ) (hn : 4 ≤ n)
    (hnp : ¬ n.Prime) (hsq : Squarefree n)
    (h : ∀ p ∈ n.primeFactors, p ∣ (n / p - 1) ∧ (p - 1) ∣ (n / p - 1))
    (h3 : ¬ 3 ∣ n) (h5 :   5 ∣ n) (h7 :   7 ∣ n) (h11 :   11 ∣ n) : 199 < n.primeFactors.card := by
  by_cases h13 : 13 ∣ n
  · exact False.elim (giugaIncompatible n 5 11 hn h
      (by decide) (by decide) h5 h11 (by decide) (by decide))
  · exact False.elim (giugaIncompatible n 5 11 hn h
      (by decide) (by decide) h5 h11 (by decide) (by decide))

set_option maxHeartbeats 800000 in
private theorem giugaSplitAPPA (n : ℕ) (hn : 4 ≤ n)
    (hnp : ¬ n.Prime) (hsq : Squarefree n)
    (h : ∀ p ∈ n.primeFactors, p ∣ (n / p - 1) ∧ (p - 1) ∣ (n / p - 1))
    (h3 : ¬ 3 ∣ n) (h5 :   5 ∣ n) (h7 :   7 ∣ n) (h11 : ¬ 11 ∣ n) : 199 < n.primeFactors.card := by
  by_cases h13 : 13 ∣ n
  · exact giugaMask18 n hn hnp hsq h h3 h5 h7 h11 h13
  · exact giugaMask19 n hn hnp hsq h h3 h5 h7 h11 h13

set_option maxHeartbeats 800000 in
private theorem giugaSplitAPAP (n : ℕ) (hn : 4 ≤ n)
    (hnp : ¬ n.Prime) (hsq : Squarefree n)
    (h : ∀ p ∈ n.primeFactors, p ∣ (n / p - 1) ∧ (p - 1) ∣ (n / p - 1))
    (h3 : ¬ 3 ∣ n) (h5 :   5 ∣ n) (h7 : ¬ 7 ∣ n) (h11 :   11 ∣ n) : 199 < n.primeFactors.card := by
  by_cases h13 : 13 ∣ n
  · exact False.elim (giugaIncompatible n 5 11 hn h
      (by decide) (by decide) h5 h11 (by decide) (by decide))
  · exact False.elim (giugaIncompatible n 5 11 hn h
      (by decide) (by decide) h5 h11 (by decide) (by decide))

set_option maxHeartbeats 800000 in
private theorem giugaSplitAPAA (n : ℕ) (hn : 4 ≤ n)
    (hnp : ¬ n.Prime) (hsq : Squarefree n)
    (h : ∀ p ∈ n.primeFactors, p ∣ (n / p - 1) ∧ (p - 1) ∣ (n / p - 1))
    (h3 : ¬ 3 ∣ n) (h5 :   5 ∣ n) (h7 : ¬ 7 ∣ n) (h11 : ¬ 11 ∣ n) : 199 < n.primeFactors.card := by
  by_cases h13 : 13 ∣ n
  · exact giugaMask22 n hn hnp hsq h h3 h5 h7 h11 h13
  · exact giugaMask23 n hn hnp hsq h h3 h5 h7 h11 h13

set_option maxHeartbeats 800000 in
private theorem giugaSplitAAPP (n : ℕ) (hn : 4 ≤ n)
    (hnp : ¬ n.Prime) (hsq : Squarefree n)
    (h : ∀ p ∈ n.primeFactors, p ∣ (n / p - 1) ∧ (p - 1) ∣ (n / p - 1))
    (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n) (h7 :   7 ∣ n) (h11 :   11 ∣ n) : 199 < n.primeFactors.card := by
  by_cases h13 : 13 ∣ n
  · exact giugaMask24 n hn hnp hsq h h3 h5 h7 h11 h13
  · exact giugaMask25 n hn hnp hsq h h3 h5 h7 h11 h13

set_option maxHeartbeats 800000 in
private theorem giugaSplitAAPA (n : ℕ) (hn : 4 ≤ n)
    (hnp : ¬ n.Prime) (hsq : Squarefree n)
    (h : ∀ p ∈ n.primeFactors, p ∣ (n / p - 1) ∧ (p - 1) ∣ (n / p - 1))
    (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n) (h7 :   7 ∣ n) (h11 : ¬ 11 ∣ n) : 199 < n.primeFactors.card := by
  by_cases h13 : 13 ∣ n
  · exact giugaMask26 n hn hnp hsq h h3 h5 h7 h11 h13
  · exact giugaMask27 n hn hnp hsq h h3 h5 h7 h11 h13

set_option maxHeartbeats 800000 in
private theorem giugaSplitAAAP (n : ℕ) (hn : 4 ≤ n)
    (hnp : ¬ n.Prime) (hsq : Squarefree n)
    (h : ∀ p ∈ n.primeFactors, p ∣ (n / p - 1) ∧ (p - 1) ∣ (n / p - 1))
    (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n) (h7 : ¬ 7 ∣ n) (h11 :   11 ∣ n) : 199 < n.primeFactors.card := by
  by_cases h13 : 13 ∣ n
  · exact giugaMask28 n hn hnp hsq h h3 h5 h7 h11 h13
  · exact giugaMask29 n hn hnp hsq h h3 h5 h7 h11 h13

set_option maxHeartbeats 800000 in
private theorem giugaSplitAAAA (n : ℕ) (hn : 4 ≤ n)
    (hnp : ¬ n.Prime) (hsq : Squarefree n)
    (h : ∀ p ∈ n.primeFactors, p ∣ (n / p - 1) ∧ (p - 1) ∣ (n / p - 1))
    (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n) (h7 : ¬ 7 ∣ n) (h11 : ¬ 11 ∣ n) : 199 < n.primeFactors.card := by
  by_cases h13 : 13 ∣ n
  · exact giugaMask30 n hn hnp hsq h h3 h5 h7 h11 h13
  · exact giugaMask31 n hn hnp hsq h h3 h5 h7 h11 h13

set_option maxHeartbeats 800000 in
private theorem giugaSplitPPP (n : ℕ) (hn : 4 ≤ n)
    (hnp : ¬ n.Prime) (hsq : Squarefree n)
    (h : ∀ p ∈ n.primeFactors, p ∣ (n / p - 1) ∧ (p - 1) ∣ (n / p - 1))
    (h3 :   3 ∣ n) (h5 :   5 ∣ n) (h7 :   7 ∣ n) : 199 < n.primeFactors.card := by
  by_cases h11 : 11 ∣ n
  · exact giugaSplitPPPP n hn hnp hsq h h3 h5 h7 h11
  · exact giugaSplitPPPA n hn hnp hsq h h3 h5 h7 h11

set_option maxHeartbeats 800000 in
private theorem giugaSplitPPA (n : ℕ) (hn : 4 ≤ n)
    (hnp : ¬ n.Prime) (hsq : Squarefree n)
    (h : ∀ p ∈ n.primeFactors, p ∣ (n / p - 1) ∧ (p - 1) ∣ (n / p - 1))
    (h3 :   3 ∣ n) (h5 :   5 ∣ n) (h7 : ¬ 7 ∣ n) : 199 < n.primeFactors.card := by
  by_cases h11 : 11 ∣ n
  · exact giugaSplitPPAP n hn hnp hsq h h3 h5 h7 h11
  · exact giugaSplitPPAA n hn hnp hsq h h3 h5 h7 h11

set_option maxHeartbeats 800000 in
private theorem giugaSplitPAP (n : ℕ) (hn : 4 ≤ n)
    (hnp : ¬ n.Prime) (hsq : Squarefree n)
    (h : ∀ p ∈ n.primeFactors, p ∣ (n / p - 1) ∧ (p - 1) ∣ (n / p - 1))
    (h3 :   3 ∣ n) (h5 : ¬ 5 ∣ n) (h7 :   7 ∣ n) : 199 < n.primeFactors.card := by
  by_cases h11 : 11 ∣ n
  · exact giugaSplitPAPP n hn hnp hsq h h3 h5 h7 h11
  · exact giugaSplitPAPA n hn hnp hsq h h3 h5 h7 h11

set_option maxHeartbeats 800000 in
private theorem giugaSplitPAA (n : ℕ) (hn : 4 ≤ n)
    (hnp : ¬ n.Prime) (hsq : Squarefree n)
    (h : ∀ p ∈ n.primeFactors, p ∣ (n / p - 1) ∧ (p - 1) ∣ (n / p - 1))
    (h3 :   3 ∣ n) (h5 : ¬ 5 ∣ n) (h7 : ¬ 7 ∣ n) : 199 < n.primeFactors.card := by
  by_cases h11 : 11 ∣ n
  · exact giugaSplitPAAP n hn hnp hsq h h3 h5 h7 h11
  · exact giugaSplitPAAA n hn hnp hsq h h3 h5 h7 h11

set_option maxHeartbeats 800000 in
private theorem giugaSplitAPP (n : ℕ) (hn : 4 ≤ n)
    (hnp : ¬ n.Prime) (hsq : Squarefree n)
    (h : ∀ p ∈ n.primeFactors, p ∣ (n / p - 1) ∧ (p - 1) ∣ (n / p - 1))
    (h3 : ¬ 3 ∣ n) (h5 :   5 ∣ n) (h7 :   7 ∣ n) : 199 < n.primeFactors.card := by
  by_cases h11 : 11 ∣ n
  · exact giugaSplitAPPP n hn hnp hsq h h3 h5 h7 h11
  · exact giugaSplitAPPA n hn hnp hsq h h3 h5 h7 h11

set_option maxHeartbeats 800000 in
private theorem giugaSplitAPA (n : ℕ) (hn : 4 ≤ n)
    (hnp : ¬ n.Prime) (hsq : Squarefree n)
    (h : ∀ p ∈ n.primeFactors, p ∣ (n / p - 1) ∧ (p - 1) ∣ (n / p - 1))
    (h3 : ¬ 3 ∣ n) (h5 :   5 ∣ n) (h7 : ¬ 7 ∣ n) : 199 < n.primeFactors.card := by
  by_cases h11 : 11 ∣ n
  · exact giugaSplitAPAP n hn hnp hsq h h3 h5 h7 h11
  · exact giugaSplitAPAA n hn hnp hsq h h3 h5 h7 h11

set_option maxHeartbeats 800000 in
private theorem giugaSplitAAP (n : ℕ) (hn : 4 ≤ n)
    (hnp : ¬ n.Prime) (hsq : Squarefree n)
    (h : ∀ p ∈ n.primeFactors, p ∣ (n / p - 1) ∧ (p - 1) ∣ (n / p - 1))
    (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n) (h7 :   7 ∣ n) : 199 < n.primeFactors.card := by
  by_cases h11 : 11 ∣ n
  · exact giugaSplitAAPP n hn hnp hsq h h3 h5 h7 h11
  · exact giugaSplitAAPA n hn hnp hsq h h3 h5 h7 h11

set_option maxHeartbeats 800000 in
private theorem giugaSplitAAA (n : ℕ) (hn : 4 ≤ n)
    (hnp : ¬ n.Prime) (hsq : Squarefree n)
    (h : ∀ p ∈ n.primeFactors, p ∣ (n / p - 1) ∧ (p - 1) ∣ (n / p - 1))
    (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n) (h7 : ¬ 7 ∣ n) : 199 < n.primeFactors.card := by
  by_cases h11 : 11 ∣ n
  · exact giugaSplitAAAP n hn hnp hsq h h3 h5 h7 h11
  · exact giugaSplitAAAA n hn hnp hsq h h3 h5 h7 h11

set_option maxHeartbeats 800000 in
private theorem giugaSplitPP (n : ℕ) (hn : 4 ≤ n)
    (hnp : ¬ n.Prime) (hsq : Squarefree n)
    (h : ∀ p ∈ n.primeFactors, p ∣ (n / p - 1) ∧ (p - 1) ∣ (n / p - 1))
    (h3 :   3 ∣ n) (h5 :   5 ∣ n) : 199 < n.primeFactors.card := by
  by_cases h7 : 7 ∣ n
  · exact giugaSplitPPP n hn hnp hsq h h3 h5 h7
  · exact giugaSplitPPA n hn hnp hsq h h3 h5 h7

set_option maxHeartbeats 800000 in
private theorem giugaSplitPA (n : ℕ) (hn : 4 ≤ n)
    (hnp : ¬ n.Prime) (hsq : Squarefree n)
    (h : ∀ p ∈ n.primeFactors, p ∣ (n / p - 1) ∧ (p - 1) ∣ (n / p - 1))
    (h3 :   3 ∣ n) (h5 : ¬ 5 ∣ n) : 199 < n.primeFactors.card := by
  by_cases h7 : 7 ∣ n
  · exact giugaSplitPAP n hn hnp hsq h h3 h5 h7
  · exact giugaSplitPAA n hn hnp hsq h h3 h5 h7

set_option maxHeartbeats 800000 in
private theorem giugaSplitAP (n : ℕ) (hn : 4 ≤ n)
    (hnp : ¬ n.Prime) (hsq : Squarefree n)
    (h : ∀ p ∈ n.primeFactors, p ∣ (n / p - 1) ∧ (p - 1) ∣ (n / p - 1))
    (h3 : ¬ 3 ∣ n) (h5 :   5 ∣ n) : 199 < n.primeFactors.card := by
  by_cases h7 : 7 ∣ n
  · exact giugaSplitAPP n hn hnp hsq h h3 h5 h7
  · exact giugaSplitAPA n hn hnp hsq h h3 h5 h7

set_option maxHeartbeats 800000 in
private theorem giugaSplitAA (n : ℕ) (hn : 4 ≤ n)
    (hnp : ¬ n.Prime) (hsq : Squarefree n)
    (h : ∀ p ∈ n.primeFactors, p ∣ (n / p - 1) ∧ (p - 1) ∣ (n / p - 1))
    (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n) : 199 < n.primeFactors.card := by
  by_cases h7 : 7 ∣ n
  · exact giugaSplitAAP n hn hnp hsq h h3 h5 h7
  · exact giugaSplitAAA n hn hnp hsq h h3 h5 h7

set_option maxHeartbeats 800000 in
private theorem giugaSplitP (n : ℕ) (hn : 4 ≤ n)
    (hnp : ¬ n.Prime) (hsq : Squarefree n)
    (h : ∀ p ∈ n.primeFactors, p ∣ (n / p - 1) ∧ (p - 1) ∣ (n / p - 1))
    (h3 :   3 ∣ n) : 199 < n.primeFactors.card := by
  by_cases h5 : 5 ∣ n
  · exact giugaSplitPP n hn hnp hsq h h3 h5
  · exact giugaSplitPA n hn hnp hsq h h3 h5

set_option maxHeartbeats 800000 in
private theorem giugaSplitA (n : ℕ) (hn : 4 ≤ n)
    (hnp : ¬ n.Prime) (hsq : Squarefree n)
    (h : ∀ p ∈ n.primeFactors, p ∣ (n / p - 1) ∧ (p - 1) ∣ (n / p - 1))
    (h3 : ¬ 3 ∣ n) : 199 < n.primeFactors.card := by
  by_cases h5 : 5 ∣ n
  · exact giugaSplitAP n hn hnp hsq h h3 h5
  · exact giugaSplitAA n hn hnp hsq h h3 h5

set_option maxHeartbeats 800000 in
private theorem giugaSplit (n : ℕ) (hn : 4 ≤ n)
    (hnp : ¬ n.Prime) (hsq : Squarefree n)
    (h : ∀ p ∈ n.primeFactors, p ∣ (n / p - 1) ∧ (p - 1) ∣ (n / p - 1))
     : 199 < n.primeFactors.card := by
  by_cases h3 : 3 ∣ n
  · exact giugaSplitP n hn hnp hsq h h3
  · exact giugaSplitA n hn hnp hsq h h3

theorem target_bound : target_pred 200 := by
  refine ⟨by norm_num, ?_⟩
  intro n hn hnp hsq h
  have hn4 : 4 ≤ n := by
    by_contra! hlo
    have hn23 : n = 2 ∨ n = 3 := by omega
    rcases hn23 with rfl | rfl <;> exact hnp (by decide)
  have hcard : 199 < n.primeFactors.card := giugaSplit n hn4 hnp hsq
    (fun p hp => h p (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hp).2.1)
  exact_mod_cast (Nat.succ_le_of_lt hcard)


end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
