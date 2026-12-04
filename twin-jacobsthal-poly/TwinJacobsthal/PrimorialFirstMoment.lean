import TwinJacobsthal.FirstMomentTwin
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.PrimeFin

namespace TwinJacobsthal
open scoped BigOperators

/-- Consecutive prime indices, with zero-based indexing: index 0 is 2. -/
noncomputable def primeBlock (start count : ℕ) : List ℕ :=
  (List.range' start count).map (Nat.nth Nat.Prime)

/-- P_n, the product of the first n primes (distinct from the bound-indexed
primorial convention used by Mathlib's Nat.primorial). -/
noncomputable def indexedPrimorial (n : ℕ) : ℕ := (primeBlock 0 n).prod

/-- The density V_{>=5}(p_k^+) in Theorem 2.3: primes with indices 2,...,k-1. -/
noncomputable def primorialTwoDensity (k : ℕ) : ℚ :=
  twoResidueDensity (primeBlock 2 (k-2)).toFinset

theorem primeBlock_length (s n : ℕ) : (primeBlock s n).length = n := by
  simp [primeBlock]

theorem primeBlock_support (s n : ℕ) : PrimeSupport (primeBlock s n) := by
  refine ⟨(List.nodup_range' (s := s) (n := n) 1 (by decide)).map (Nat.nth_injective Nat.infinite_setOf_prime),?_⟩
  intro p hp
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
  exact Nat.nth_mem_of_infinite Nat.infinite_setOf_prime i

theorem primeBlock_append (s m n : ℕ) :
    primeBlock s m ++ primeBlock (s+m) n = primeBlock s (m+n) := by
  simp only [primeBlock,← List.map_append,List.range'_append_1]

theorem primeBlock_zero_two : primeBlock 0 2 = [2,3] := by
  simp [primeBlock,List.range'_succ]

theorem primeBlock_ge_five {s n p : ℕ} (hs : 2 ≤ s) (hp : p ∈ primeBlock s n) :
    5 ≤ p := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  obtain ⟨j,hj,rfl⟩ := List.mem_range'.mp hi
  have hm := Nat.nth_monotone Nat.infinite_setOf_prime (show 2 ≤ s+1*j by omega)
  simpa using hm

theorem indexedPrimorial_six {n : ℕ} (hn : 2 ≤ n) :
    indexedPrimorial n = 6*(primeBlock 2 (n-2)).prod := by
  have he := primeBlock_append 0 2 (n-2)
  rw [Nat.add_sub_of_le hn,primeBlock_zero_two] at he
  unfold indexedPrimorial
  rw [← he]
  simp [List.prod_append]
  ring

theorem primeBlock_split {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    primeBlock 2 (k-2) ++ primeBlock k (n-k) = primeBlock 2 (n-2) := by
  have h := primeBlock_append 2 (k-2) (n-k)
  have ha : 2+(k-2) = k := by omega
  have hb : (k-2)+(n-k) = n-2 := by omega
  simpa [ha,hb] using h

theorem primeBlock_split_disjoint {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    List.Disjoint (primeBlock 2 (k-2)) (primeBlock k (n-k)) := by
  have h := (primeBlock_support 2 (n-2)).1
  rw [← primeBlock_split hk2 hkn] at h
  exact (List.nodup_append.mp h).2.2

theorem primorialTwoDensity_pos (k : ℕ) : 0 < primorialTwoDensity k := by
  apply twoResidueDensity_pos
  intro p hp
  have := primeBlock_ge_five (by omega : 2 ≤ 2) (List.mem_toFinset.mp hp)
  omega

/-- The density is exactly the product over the third through kth primes. -/
theorem primorialTwoDensity_eq_product {k : ℕ} (hk : 2 ≤ k) :
    primorialTwoDensity k =
      ∏ i ∈ Finset.Ico 2 k, (1-2/(Nat.nth Nat.Prime i : ℚ)) := by
  unfold primorialTwoDensity twoResidueDensity primeBlock
  have hmap : ((List.range' 2 (k-2)).map (Nat.nth Nat.Prime)).toFinset =
      (List.range' 2 (k-2)).toFinset.image (Nat.nth Nat.Prime) := by
    ext p
    simp
  rw [hmap,Finset.prod_image]
  · rw [List.toFinset_range'_1,Nat.add_sub_of_le hk]
  · intro i hi j hj he
    exact Nat.nth_injective Nat.infinite_setOf_prime he

theorem indexedPrimorial_squarefree (n : ℕ) : Squarefree (indexedPrimorial n) :=
  (primeBlock_support 0 n).squarefree

theorem indexedPrimorial_omega (n : ℕ) : (indexedPrimorial n).primeFactors.card = n :=
  (primeBlock_support 0 n).omega.trans (primeBlock_length 0 n)

/-- The exact finite paired first-moment inequality in Theorem 2.3(1).
The valid endpoint k=n is included in addition to the paper's k<n range. -/
theorem paired_primorial_firstMoment {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    6*⌈(2*((n-k : ℕ) : ℚ)+1)/primorialTwoDensity k⌉₊ ≤
      pairedJacobsthal (indexedPrimorial n) := by
  have he := primeBlock_split hk2 hkn
  have h5 : ∀ p ∈ primeBlock 2 (k-2) ++ primeBlock k (n-k), 5 ≤ p := by
    rw [he]
    exact fun p hp => primeBlock_ge_five (by omega) hp
  have h := paired_firstMoment_lower (primeBlock_support 2 (k-2))
    (primeBlock_support k (n-k)) (primeBlock_split_disjoint hk2 hkn) h5
  rw [primeBlock_length,he,← indexedPrimorial_six (by omega)] at h
  exact h

/-- A slightly stronger twin ceiling obtained from exact modulo-six condensation. -/
theorem twin_primorial_firstMoment_strong {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    6*⌈(((n-k : ℕ) : ℚ)+1)/primorialTwoDensity k⌉₊ ≤
      twinJacobsthal (indexedPrimorial n) := by
  have he := primeBlock_split hk2 hkn
  have h5 : ∀ p ∈ primeBlock 2 (k-2) ++ primeBlock k (n-k), 5 ≤ p := by
    rw [he]
    exact fun p hp => primeBlock_ge_five (by omega) hp
  have h := twin_firstMoment_lower (primeBlock_support 2 (k-2))
    (primeBlock_support k (n-k)) (primeBlock_split_disjoint hk2 hkn) h5
  rw [primeBlock_length,he,← indexedPrimorial_six (by omega)] at h
  exact h

/-- The exact uncondensed twin ceiling as printed in Theorem 2.3(1). -/
theorem twin_primorial_firstMoment {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    ⌈6*(((n-k : ℕ) : ℚ)+1)/primorialTwoDensity k⌉₊ ≤
      twinJacobsthal (indexedPrimorial n) := by
  have he := primeBlock_split hk2 hkn
  have h5 : ∀ p ∈ primeBlock 2 (k-2) ++ primeBlock k (n-k), 5 ≤ p := by
    rw [he]
    exact fun p hp => primeBlock_ge_five (by omega) hp
  have h := twin_firstMoment_paper_lower (primeBlock_support 2 (k-2))
    (primeBlock_support k (n-k)) (primeBlock_split_disjoint hk2 hkn) h5
  rw [primeBlock_length,he,← indexedPrimorial_six (by omega)] at h
  exact h

/-- The maxima over the paper's index range 2 <= k < n. -/
noncomputable def pairedFirstMomentBound (n : ℕ) : ℕ :=
  (Finset.Ico 2 n).sup (fun k => 6*⌈(2*((n-k : ℕ) : ℚ)+1)/primorialTwoDensity k⌉₊)

noncomputable def twinFirstMomentBound (n : ℕ) : ℕ :=
  (Finset.Ico 2 n).sup (fun k => ⌈6*(((n-k : ℕ) : ℚ)+1)/primorialTwoDensity k⌉₊)

theorem paired_primorial_firstMoment_max (n : ℕ) :
    pairedFirstMomentBound n ≤ pairedJacobsthal (indexedPrimorial n) := by
  apply Finset.sup_le
  intro k hk
  exact paired_primorial_firstMoment (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2.le

theorem twin_primorial_firstMoment_max (n : ℕ) :
    twinFirstMomentBound n ≤ twinJacobsthal (indexedPrimorial n) := by
  apply Finset.sup_le
  intro k hk
  exact twin_primorial_firstMoment (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2.le

end TwinJacobsthal
