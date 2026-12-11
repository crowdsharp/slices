import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

namespace SharpBounds

/-- Airtight Mathlib-bound spec: any weak Giuga number (`n ≥ 2` composite, squarefree,
    `∀ p prime, p ∣ n → p ∣ (n / p - 1)`) satisfies `∑_{p ∣ n} 1/p - 1/n ≥ C` (`C = 1`). -/
def B22GiugaReciprocalSumCriterionBound (C : ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ¬ n.Prime → Squarefree n →
    (∀ p : ℕ, p.Prime → p ∣ n → p ∣ (n / p - 1)) →
    C ≤ (∑ p ∈ n.primeFactors, (p : ℝ)⁻¹) - (n : ℝ)⁻¹

end SharpBounds

namespace SharpBounds

/- @donor: giuga-residue-block-congruence | Exact composite Giuga equivalence by finite-field power sums, residue-block decomposition, and CRT over distinct primes. -/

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

theorem target_bound : B22GiugaReciprocalSumCriterionBound (1 : ℝ) :=
  giugaReciprocal

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
