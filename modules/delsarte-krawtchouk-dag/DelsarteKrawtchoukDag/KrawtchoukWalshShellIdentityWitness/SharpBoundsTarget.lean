import DelsarteKrawtchoukDag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Finset.Prod

open scoped Classical

namespace DelsarteKrawtchoukDag.KrawtchoukWalshShellIdentityWitness


theorem krawtchouk_walsh_id_ok : DelsarteKrawtchoukDag.Specs.KrawtchoukWalshShellIdentityWitnessSpec := by
  classical
  intro n k u v _
  let D := Finset.univ.filter (fun i : Fin n => u i ≠ v i)
  let E : Finset (Fin n) := Finset.univ \ D
  let K : Finset (Finset (Fin n)) := Finset.univ.filter (fun S => S.card = k)
  let overlap (S : Finset (Fin n)) := (S ∩ D).card
  change (∑ j ∈ Finset.range (k + 1),
    (-1 : ℤ) ^ j * (Nat.choose D.card j : ℤ) * (Nat.choose (n - D.card) (k - j) : ℤ)) =
    ∑ S ∈ K, ∏ i ∈ S, if u i ≠ v i then (-1 : ℤ) else 1
  have hE : E.card = n - D.card := by
    simp [E, Finset.card_sdiff_of_subset (Finset.subset_univ D)]
  have split (A B : Finset (Fin n)) (hA : A ⊆ D) (hB : B ⊆ E) :
      (A ∪ B) ∩ D = A ∧ (A ∪ B) \ D = B ∧ Disjoint A B := by
    have hBD {i : Fin n} (hi : i ∈ B) : i ∉ D := (Finset.mem_sdiff.mp (hB hi)).2
    refine ⟨?_, ?_, Finset.disjoint_left.mpr (fun i hi hj => hBD hj (hA hi))⟩
    · ext i
      simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨h, hd⟩ => h.resolve_right (fun hb => hBD hb hd),
        fun ha => ⟨Or.inl ha, hA ha⟩⟩
    · ext i
      simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun ⟨h, hd⟩ => h.resolve_left (fun ha => hd (hA ha)),
        fun hb => ⟨Or.inr hb, hBD hb⟩⟩
  have hcount (j : ℕ) (hjk : j ≤ k) :
      (K.filter (fun S => overlap S = j)).card =
        (Nat.choose D.card j) * (Nat.choose (n - D.card) (k - j)) := by
    rw [← hE, ← Finset.card_powersetCard j D, ← Finset.card_powersetCard (k - j) E,
      ← Finset.card_product]
    refine Finset.card_bij' (fun S _ => (S ∩ D, S \ D))
      (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
    · intro S hS
      obtain ⟨hS, hj⟩ := Finset.mem_filter.mp hS
      have hk' : S.card = k := (Finset.mem_filter.mp hS).2
      have hc := Finset.card_sdiff_add_card_inter S D
      change (S ∩ D).card = j at hj
      rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
      exact ⟨⟨Finset.inter_subset_right, hj⟩,
        ⟨fun i hi => Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, (Finset.mem_sdiff.mp hi).2⟩,
          by change (S \ D).card = k - j; omega⟩⟩
    · intro p hp
      obtain ⟨hA, hB⟩ := Finset.mem_product.mp hp
      obtain ⟨hAD, hcA⟩ := Finset.mem_powersetCard.mp hA
      obtain ⟨hBE, hcB⟩ := Finset.mem_powersetCard.mp hB
      obtain ⟨hi, _, hd⟩ := split p.1 p.2 hAD hBE
      have hsum := Finset.card_union_of_disjoint hd
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [hsum, hcA, hcB]; omega
      · change ((p.1 ∪ p.2) ∩ D).card = j
        rw [hi, hcA]
    · intro S hS
      ext i
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      by_cases hi : i ∈ D <;> simp [hi]
    · intro p hp
      obtain ⟨hA, hB⟩ := Finset.mem_product.mp hp
      obtain ⟨hi, hd, _⟩ := split p.1 p.2
        (Finset.mem_powersetCard.mp hA).1 (Finset.mem_powersetCard.mp hB).1
      exact Prod.ext hi hd
  have hsign (S : Finset (Fin n)) :
      (∏ i ∈ S, if u i ≠ v i then (-1 : ℤ) else 1) = (-1 : ℤ) ^ overlap S := by
    have hf : S.filter (fun i => u i ≠ v i) = S ∩ D := by
      ext i
      simp [D]
    rw [← Finset.prod_filter, Finset.prod_const, hf]
  have hmaps (S : Finset (Fin n)) (hS : S ∈ K) : overlap S ∈ Finset.range (k + 1) := by
    have hle := Finset.card_le_card (Finset.inter_subset_left (s₁ := S) (s₂ := D))
    have hk' := (Finset.mem_filter.mp hS).2
    have : overlap S ≤ k := by simpa [overlap, hk'] using hle
    exact Finset.mem_range.mpr (by omega)
  simp only [hsign]
  rw [← Finset.sum_fiberwise_of_maps_to' hmaps (fun j => (-1 : ℤ) ^ j)]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_const, nsmul_eq_mul, hcount j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)), Nat.cast_mul]
  ac_rfl

end DelsarteKrawtchoukDag.KrawtchoukWalshShellIdentityWitness
