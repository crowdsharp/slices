import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Sym.Card
import Mathlib.NumberTheory.PrimeCounting

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B22SmoothDebruijnPsiLowerBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B22SmoothDebruijnPsiLowerBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sm/b22-smooth-debruijn-psi-lower/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec: for all integers `x ≥ y ≥ 2` with `u = ⌊log x / log y⌋`,
    the `y`-smooth count `Ψ(x, y)` satisfies `Ψ(x, y) ≥ C * binom(π(y) + u, u)` (`C = 1` exact). -/
def B22SmoothDebruijnPsiLowerBound (C : ℝ) : Prop :=
  ∀ x y : ℕ, 2 ≤ y → y ≤ x →
    let u := Nat.floor (Real.log (x : ℝ) / Real.log (y : ℝ))
    let psi := ((Finset.Icc 1 x).filter (fun n => ∀ p : ℕ, p.Prime → p ∣ n → p ≤ y)).card
    C * ((Nat.choose (Nat.primeCounting y + u) u : ℕ) : ℝ) ≤ (psi : ℝ)

private lemma primeFactors_with_ones (s : Multiset ℕ) (h : ∀ p ∈ s, p = 1 ∨ p.Prime) :
    (s.prod.primeFactorsList : Multiset ℕ) = s.filter (· ≠ 1) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons p s ih =>
    have hs (q : ℕ) (hq : q ∈ s) := h q (Multiset.mem_cons_of_mem hq)
    rcases h p (Multiset.mem_cons_self _ _) with rfl | hp
    · simpa only [Multiset.prod_cons, one_mul, Multiset.filter_cons, ne_eq, not_true_eq_false, ite_false,
        zero_add]
        using ih hs
    · have hne : s.prod ≠ 0 := Multiset.prod_ne_zero (by
        intro h0
        exact (hs 0 h0).elim (by decide) Nat.not_prime_zero)
      have he : (((p * s.prod).primeFactorsList : List ℕ) : Multiset ℕ) =
          (p.primeFactorsList ++ s.prod.primeFactorsList : List ℕ) :=
        Quot.sound (Nat.perm_primeFactorsList_mul hp.ne_zero hne)
      rw [Multiset.prod_cons, he, ← Multiset.coe_add, Nat.primeFactorsList_prime hp,
        Multiset.coe_singleton, Multiset.singleton_add, ih hs,
        Multiset.filter_cons_of_pos (p := fun n => n ≠ 1) s hp.ne_one]

private lemma primeMultiset_eq_of_product {s t : Multiset ℕ}
    (hs : ∀ p ∈ s, p = 1 ∨ p.Prime) (ht : ∀ p ∈ t, p = 1 ∨ p.Prime)
    (hc : s.card = t.card) (hp : s.prod = t.prod) : s = t := by
  have hf := (primeFactors_with_ones s hs).symm.trans
    (hp ▸ primeFactors_with_ones t ht)
  apply Multiset.ext.mpr
  intro p
  by_cases h : p = 1
  · subst p
    have hcount (m : Multiset ℕ) : (m.filter (· ≠ 1)).card + m.count 1 = m.card := by
      have h := congrArg Multiset.card (m.filter_add_not (· ≠ 1))
      rw [Multiset.count_eq_card_filter_eq]
      have he : m.filter (fun n => ¬ n ≠ 1) = m.filter (fun n => 1 = n) :=
        Multiset.filter_congr (fun n _ => not_not.trans eq_comm)
      simpa only [Multiset.card_add, he] using h
    have ha := hcount s
    have hb := hcount t
    rw [hf, hc] at ha
    omega
  · have he := congrArg (Multiset.count p) hf
    rw [Multiset.count_filter_of_pos (p := fun n => n ≠ 1) h,
      Multiset.count_filter_of_pos (p := fun n => n ≠ 1) h] at he
    exact he

theorem target_bound : B22SmoothDebruijnPsiLowerBound (1) := by
  classical
  intro x y hy hxy
  let u := Nat.floor (Real.log (x : ℝ) / Real.log (y : ℝ))
  let S := insert 1 y.primesLE
  let P := (Finset.Icc 1 x).filter (fun n => ∀ p : ℕ, p.Prime → p ∣ n → p ≤ y)
  have hS : S.card = Nat.primeCounting y + 1 := by
    rw [Finset.card_insert_of_notMem (show 1 ∉ y.primesLE from
      fun h => Nat.not_prime_one (Nat.prime_of_mem_primesLE h)), Nat.primesLE_card_eq_primeCounting]
  have hposx : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hposy : (0 : ℝ) < y := by exact_mod_cast (show 0 < y by omega)
  have hlogy : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast hy)
  have hfloor : (u : ℝ) * Real.log (y : ℝ) ≤ Real.log (x : ℝ) :=
    (le_div_iff₀ hlogy).mp (Nat.floor_le (div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ x by omega))) hlogy.le))
  have hyx : y ^ u ≤ x := by
    have hle : (y : ℝ) ^ u ≤ (x : ℝ) := (Real.log_le_log_iff (pow_pos hposy _) hposx).mp (by
      rw [Real.log_pow]
      exact hfloor)
    exact_mod_cast hle
  let factors (s : Sym (↑S) u) := (s : Multiset (↑S)).map (Subtype.val : (↑S) → ℕ)
  have hlen (s : Sym (↑S) u) : (factors s).card = u := by
    simp only [factors, Multiset.card_map, Sym.card_coe]
  have hmem (s : Sym (↑S) u) (p : ℕ) (hp : p ∈ factors s) :
      p = 1 ∨ p ≤ y ∧ p.Prime := by
    obtain ⟨q, _, rfl⟩ := Multiset.mem_map.mp hp
    exact (Finset.mem_insert.mp q.2).imp id (fun h => Nat.mem_primesLE.mp h)
  have hclass (s : Sym (↑S) u) : ∀ p ∈ factors s, p = 1 ∨ p.Prime :=
    fun p hp => (hmem s p hp).imp id And.right
  let product (s : Sym (↑S) u) : ↑P := ⟨(factors s).prod, by
    have hn : (factors s).prod ≠ 0 :=
      Multiset.prod_ne_zero (fun h0 => (hclass s 0 h0).elim (by decide) Nat.not_prime_zero)
    have hle : (factors s).prod ≤ x := by
      have hpy : ∀ p ∈ factors s, p ≤ y :=
        fun p hp => (hmem s p hp).elim (fun h => h.symm ▸ (show 1 ≤ y by omega)) And.left
      have ht := Multiset.prod_le_pow_card (factors s) y hpy
      rw [hlen s] at ht
      exact ht.trans hyx
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hle⟩, ?_⟩
    intro p hp hd
    have hpf : p ∈ ((factors s).prod.primeFactorsList : Multiset ℕ) :=
      (Nat.mem_primeFactorsList hn).mpr ⟨hp, hd⟩
    rw [primeFactors_with_ones _ (hclass s)] at hpf
    exact ((hmem s p (Multiset.mem_filter.mp hpf).1).resolve_left hp.ne_one).1⟩
  have hprod : Function.Injective product := by
    intro s t h
    have hp : (factors s).prod = (factors t).prod := congrArg Subtype.val h
    have hf := primeMultiset_eq_of_product (hclass s) (hclass t) ((hlen s).trans (hlen t).symm) hp
    exact Subtype.ext (Multiset.map_injective Subtype.val_injective hf)
  have hc := Fintype.card_le_of_injective product hprod
  rw [Sym.card_sym_eq_choose, Fintype.card_coe, Fintype.card_coe, hS] at hc
  have he : Nat.primeCounting y + 1 + u - 1 = Nat.primeCounting y + u := by omega
  rw [he] at hc
  change 1 * (Nat.choose (Nat.primeCounting y + u) u : ℝ) ≤ (P.card : ℝ)
  rw [one_mul]
  exact_mod_cast hc

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
