import TwinJacobsthal.Pass210PrimeBatchRaw
import Pass108.PrimeCheck
import Subcubic.PrimeVariationAbel
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

namespace TwinJacobsthal.Pass210
open Oppermann
noncomputable section

private noncomputable def candidates : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | n+1, a, gaps =>
      let p := a+gaps%256+1
      p :: candidates n p (gaps >>> 8)

private theorem candidates_length (n a gaps : ℕ) : (candidates n a gaps).length=n := by
  induction n generalizing a gaps with
  | zero => rfl
  | succ n ih => simp only [candidates,List.length_cons,ih]

private theorem candidates_gt {p n a gaps : ℕ} (hp : p ∈ candidates n a gaps) : a<p := by
  induction n generalizing a gaps with
  | zero => simp [candidates] at hp
  | succ n ih =>
      simp only [candidates,List.mem_cons] at hp
      rcases hp with rfl | hp
      · omega
      · have h := ih hp
        omega

private theorem candidates_nodup (n a gaps : ℕ) : (candidates n a gaps).Nodup := by
  induction n generalizing a gaps with
  | zero => exact List.nodup_nil
  | succ n ih =>
      simp only [candidates,List.nodup_cons]
      exact ⟨fun h => (candidates_gt h).false,ih _ _⟩

private theorem scan_end_ge (n a gaps : ℕ) : a≤(batchScan n a gaps).1 := by
  induction n generalizing a gaps with
  | zero => exact le_rfl
  | succ n ih =>
      simp only [batchScan]
      exact (by omega : a≤a+gaps%256+1).trans (ih _ _)

private theorem candidates_le_end {p n a gaps : ℕ} (hp : p ∈ candidates n a gaps) :
    p≤(batchScan n a gaps).1 := by
  induction n generalizing a gaps with
  | zero => simp [candidates] at hp
  | succ n ih =>
      simp only [candidates,List.mem_cons] at hp
      simp only [batchScan]
      rcases hp with rfl | hp
      · exact scan_end_ge n _ _
      · exact ih hp

private theorem scan_product (n a gaps : ℕ) :
    (batchScan n a gaps).2 = (candidates n a gaps).prod := by
  induction n generalizing a gaps with
  | zero => rfl
  | succ n ih => simp only [batchScan,candidates,List.prod_cons,ih]

/-- Coprimality of the whole candidate product with a factorial proves
each candidate prime, once the factorial's square covers the interval. -/
private theorem prime_batch_sound {lo limit : ℕ} {row : PrimeBatch}
    (hlo : 2≤lo) (h : checkPrimeBatch lo limit row=true) :
    lo≤row.stop ∧ row.size≤(primeWindow (lo:ℝ) (row.stop:ℝ)).card := by
  have hc : lo<row.stop ∧ row.stop≤limit^2 ∧
      (batchScan row.size (lo-1) row.gaps).1<row.stop ∧
      Nat.gcd (batchScan row.size (lo-1) row.gaps).2 limit.factorial=1 := of_decide_eq_true h
  let ps := candidates row.size (lo-1) row.gaps
  have hcProd : Nat.Coprime ps.prod limit.factorial := by
    have hG := hc.2.2.2
    rw [scan_product] at hG
    exact hG
  have hsub : ps.toFinset ⊆ primeWindow (lo:ℝ) (row.stop:ℝ) := by
    intro p hp
    have hmem : p∈ps := List.mem_toFinset.mp hp
    have hstart := candidates_gt hmem
    have hlast := candidates_le_end hmem
    have hpLo : lo≤p := by omega
    have hpHi : p<row.stop := hlast.trans_lt hc.2.2.1
    have hcop := hcProd.of_dvd_left (List.dvd_prod hmem)
    have hPrime := Subcubic.Pass108.prime_of_factorial_coprime
      (hlo.trans hpLo) (hpHi.le.trans hc.2.1) hcop
    exact mem_primeWindow.mpr ⟨hPrime,by exact_mod_cast hpLo,by exact_mod_cast hpHi⟩
  have hlen : ps.toFinset.card=row.size := by
    rw [List.toFinset_card_of_nodup (candidates_nodup _ _ _),candidates_length]
  exact ⟨hc.1.le,hlen ▸ Finset.card_le_card hsub⟩

private theorem prime_window_card_add {a b c : ℕ} (hab : a≤b) (hbc : b≤c) :
    (primeWindow (a:ℝ) (c:ℝ)).card =
      (primeWindow (a:ℝ) (b:ℝ)).card+(primeWindow (b:ℝ) (c:ℝ)).card := by
  have he : primeWindow (a:ℝ) (c:ℝ) =
      primeWindow (a:ℝ) (b:ℝ) ∪ primeWindow (b:ℝ) (c:ℝ) := by
    ext p
    simp only [mem_primeWindow,Finset.mem_union,Nat.cast_le,Nat.cast_lt]
    constructor
    · rintro ⟨hp,h₁,h₂⟩
      by_cases h : p<b
      · exact Or.inl ⟨hp,h₁,h⟩
      · exact Or.inr ⟨hp,le_of_not_gt h,h₂⟩
    · rintro (⟨hp,h₁,h₂⟩|⟨hp,h₁,h₂⟩)
      · exact ⟨hp,h₁,h₂.trans_le hbc⟩
      · exact ⟨hp,hab.trans h₁,h₂⟩
  have hd : Disjoint (primeWindow (a:ℝ) (b:ℝ)) (primeWindow (b:ℝ) (c:ℝ)) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact (not_le_of_gt (mem_primeWindow.mp hp).2.2) (mem_primeWindow.mp hq).2.1
  rw [he,Finset.card_union_of_disjoint hd]

/-- A list of disjoint batches certifies a lower bound on the prime count.
Primes may be omitted from the supplied lists. -/
theorem checked_prime_batches {lo hi limit : ℕ} {rows : List PrimeBatch}
    (hlo : 2≤lo) (h : checkPrimeBatches hi limit lo rows=true) :
    lo≤hi ∧ batchesSize rows≤(primeWindow (lo:ℝ) (hi:ℝ)).card := by
  induction rows generalizing lo with
  | nil =>
      exact ⟨of_decide_eq_true h,Nat.zero_le _⟩
  | cons row rest ih =>
      simp only [checkPrimeBatches,Bool.and_eq_true] at h
      obtain ⟨hstart,hhead⟩ := prime_batch_sound hlo h.1
      obtain ⟨hend,htail⟩ := ih (hlo.trans hstart) h.2
      refine ⟨hstart.trans hend,?_⟩
      rw [batchesSize,prime_window_card_add hstart hend]
      exact Nat.add_le_add hhead htail

/-- Join adjacent prime count bounds without forming a combined witness list. -/
theorem join_prime_count_bounds {a m b p q : ℕ}
    (h₁ : a≤m ∧ p≤(primeWindow (a:ℝ) (m:ℝ)).card)
    (h₂ : m≤b ∧ q≤(primeWindow (m:ℝ) (b:ℝ)).card) :
    a≤b ∧ p+q≤(primeWindow (a:ℝ) (b:ℝ)).card := by
  refine ⟨h₁.1.trans h₂.1,?_⟩
  rw [prime_window_card_add h₁.1 h₂.1]
  exact Nat.add_le_add h₁.2 h₂.2

end
end TwinJacobsthal.Pass210
