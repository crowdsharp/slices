import Goldbach.Basic
import Goldbach.OrderedBoxes127
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List

namespace Goldbach.ExplicitP2P3

/-- The canonical cofactor records exactly the prime factors after the first three. -/
structure ThreePrimeTail (b q₁ q₂ q₃ m : ℕ) : Prop where
  factorization : b = q₁ * q₂ * q₃ * m
  primeFactors : b.primeFactorsList = q₁ :: q₂ :: q₃ :: m.primeFactorsList
  prime₁ : q₁.Prime
  prime₂ : q₂.Prime
  prime₃ : q₃.Prime
  lt₁₂ : q₁ < q₂
  lt₂₃ : q₂ < q₃
  cofactor_gt : q₃ < m
  cofactor_rough : ∀ p : ℕ, p.Prime → p ∣ m → q₃ < p

theorem threePrimeTail_exists {b : ℕ} (hb : b ≠ 0) (hsq : Squarefree b)
    (hbad : 4 ≤ bigOmega b) : ∃ q₁ q₂ q₃ m, ThreePrimeTail b q₁ q₂ q₃ m := by
  have hlen : 4 ≤ b.primeFactorsList.length := hbad
  obtain ⟨q₁, q₂, q₃, q₄, tail, hL⟩ :
      ∃ q₁ q₂ q₃ q₄ tail, b.primeFactorsList = q₁ :: q₂ :: q₃ :: q₄ :: tail := by
    generalize b.primeFactorsList = l at hlen ⊢
    match l with
    | [] => simp at hlen
    | [_] => simp at hlen
    | [_, _] => simp at hlen
    | [_, _, _] => simp at hlen
    | a :: b :: c :: d :: rest => exact ⟨a, b, c, d, rest, rfl⟩
  let m := (q₄ :: tail).prod
  have hsorted := Nat.primeFactorsList_sorted b
  have hnodup := hsq.nodup_primeFactorsList
  rw [hL] at hsorted hnodup
  have hsorted₂ := (List.pairwise_cons.mp hsorted).2
  have hsorted₃ := (List.pairwise_cons.mp hsorted₂).2
  have hsorted₄ := (List.pairwise_cons.mp hsorted₃).2
  have hnodup₂ := (List.nodup_cons.mp hnodup).2
  have hnodup₃ := (List.nodup_cons.mp hnodup₂).2
  have hlt₁₂ : q₁ < q₂ := lt_of_le_of_ne
    ((List.pairwise_cons.mp hsorted).1 _ (by simp))
    (fun he => (List.nodup_cons.mp hnodup).1 (by simp [he]))
  have hlt₂₃ : q₂ < q₃ := lt_of_le_of_ne
    ((List.pairwise_cons.mp hsorted₂).1 _ (by simp))
    (fun he => (List.nodup_cons.mp hnodup₂).1 (by simp [he]))
  have hprimes (p : ℕ) (hp : p ∈ q₁ :: q₂ :: q₃ :: q₄ :: tail) : p.Prime :=
    Nat.prime_of_mem_primeFactorsList (hL.symm ▸ hp)
  have htail_prime (p : ℕ) (hp : p ∈ q₄ :: tail) : p.Prime :=
    hprimes p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)))
  have hmpos : 0 < m := List.prod_pos (fun p hp => (htail_prime p hp).pos)
  have htail_eq : q₄ :: tail = m.primeFactorsList :=
    List.eq_of_perm_of_sorted (Nat.primeFactorsList_unique rfl htail_prime)
      hsorted₄ (Nat.primeFactorsList_sorted m)
  have hrough (p : ℕ) (hp : p ∈ q₄ :: tail) : q₃ < p := lt_of_le_of_ne
    ((List.pairwise_cons.mp hsorted₃).1 _ hp)
    (fun he => (List.nodup_cons.mp hnodup₃).1 (he.symm ▸ hp))
  have hprod := Nat.prod_primeFactorsList hb
  rw [hL] at hprod
  refine ⟨q₁, q₂, q₃, m, ?_, ?_, hprimes _ (by simp), hprimes _ (by simp),
    hprimes _ (by simp), hlt₁₂, hlt₂₃, ?_, ?_⟩
  · simpa only [List.prod_cons, m, Nat.mul_assoc] using hprod.symm
  · rw [← htail_eq]
    exact hL
  · have htail_pos : 0 < tail.prod :=
      List.prod_pos (fun p hp => (htail_prime p (List.mem_cons_of_mem _ hp)).pos)
    exact (hrough q₄ (by simp)).trans_le (by
      change q₄ ≤ q₄ * tail.prod
      exact Nat.le_mul_of_pos_right q₄ htail_pos)
  · intro p hp hpdiv
    have hmem := (Nat.mem_primeFactorsList_iff_dvd hmpos.ne' hp).mpr hpdiv
    exact hrough p (htail_eq ▸ hmem)

theorem ThreePrimeTail.unique {b q₁ q₂ q₃ m r₁ r₂ r₃ n : ℕ}
    (h : ThreePrimeTail b q₁ q₂ q₃ m) (h' : ThreePrimeTail b r₁ r₂ r₃ n) :
    q₁ = r₁ ∧ q₂ = r₂ ∧ q₃ = r₃ ∧ m = n := by
  have he := h.primeFactors.symm.trans h'.primeFactors
  simp only [List.cons.injEq] at he
  refine ⟨he.1, he.2.1, he.2.2.1, ?_⟩
  have hm : m ≠ 0 := by have := h.cofactor_gt; omega
  have hn : n ≠ 0 := by have := h'.cofactor_gt; omega
  rw [← Nat.prod_primeFactorsList hm, ← Nat.prod_primeFactorsList hn, he.2.2.2]

theorem ThreePrimeTail.small_product {b q₁ q₂ q₃ m : ℕ}
    (h : ThreePrimeTail b q₁ q₂ q₃ m) : q₁ * q₂ * q₃ ^ 2 < b := by
  rw [h.factorization, pow_two, ← Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left h.cofactor_gt
    (Nat.mul_pos (Nat.mul_pos h.prime₁.pos h.prime₂.pos) h.prime₃.pos)

noncomputable section
open Goldbach.Audit5C

def logCoordinate (M : ℝ) (q : ℕ) : ℝ := Real.log q / Real.log M

/-- Each rejected squarefree value with at least four prime factors determines an
actual Audit 5C box and a cofactor free of primes at or below its third prime. -/
theorem ThreePrimeTail.in_audit_box {b q₁ q₂ q₃ m : ℕ} {M : ℝ}
    (h : ThreePrimeTail b q₁ q₂ q₃ m) (hM : 1 < M) (hb : (b : ℝ) ≤ M)
    (hfloor : M ^ (5 / 34 : ℝ) ≤ (q₁ : ℝ)) :
    let t₁ := logCoordinate M q₁
    let t₂ := logCoordinate M q₂
    let t₃ := logCoordinate M q₃
    (cell t₁, cell t₂, cell t₃) ∈ indices.toFinset ∧
    (node (cell t₁) ≤ t₁ ∧ t₁ < node (cell t₁ + 1)) ∧
    (node (cell t₂) ≤ t₂ ∧ t₂ < node (cell t₂ + 1)) ∧
    (node (cell t₃) ≤ t₃ ∧ t₃ < node (cell t₃ + 1)) := by
  dsimp only
  have hMpos : 0 < M := zero_lt_one.trans hM
  have hlogM : 0 < Real.log M := Real.log_pos hM
  have hp₁ : 0 < (q₁ : ℝ) := by exact_mod_cast h.prime₁.pos
  have hp₂ : 0 < (q₂ : ℝ) := by exact_mod_cast h.prime₂.pos
  have hp₃ : 0 < (q₃ : ℝ) := by exact_mod_cast h.prime₃.pos
  have hf := Real.log_le_log (Real.rpow_pos_of_pos hMpos _) hfloor
  rw [Real.log_rpow hMpos] at hf
  have hf' : 5 / 34 ≤ logCoordinate M q₁ := (le_div_iff₀ hlogM).mpr hf
  have h₁₂ : logCoordinate M q₁ ≤ logCoordinate M q₂ :=
    div_le_div_of_nonneg_right (Real.log_le_log hp₁ (by exact_mod_cast h.lt₁₂.le)) hlogM.le
  have h₂₃ : logCoordinate M q₂ ≤ logCoordinate M q₃ :=
    div_le_div_of_nonneg_right (Real.log_le_log hp₂ (by exact_mod_cast h.lt₂₃.le)) hlogM.le
  have hprod : (q₁ : ℝ) * q₂ * (q₃ : ℝ) ^ 2 ≤ M :=
    (show (q₁ : ℝ) * q₂ * (q₃ : ℝ) ^ 2 ≤ b by exact_mod_cast h.small_product.le).trans hb
  have hs := Real.log_le_log (by positivity) hprod
  rw [Real.log_mul (mul_ne_zero hp₁.ne' hp₂.ne') (pow_ne_zero _ hp₃.ne'),
    Real.log_mul hp₁.ne' hp₂.ne', Real.log_pow] at hs
  have hs' : logCoordinate M q₁ + logCoordinate M q₂ + 2 * logCoordinate M q₃ ≤ 1 := by
    unfold logCoordinate
    rw [← add_div, ← mul_div_assoc, ← add_div, div_le_iff₀ hlogM, one_mul]
    exact_mod_cast hs
  exact ⟨point_in_enumerated_box hf' h₁₂ h₂₃ hs', (cover hf' h₁₂ h₂₃ hs').2⟩

end
end Goldbach.ExplicitP2P3
