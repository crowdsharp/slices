import Pass75Rows

namespace TwinBrunSieve.Certificate75
open BrunTitchmarsh

theorem prime_mem_segment {p a len : ℕ} {ps : List ℕ}
    (he : coprimePrimeSegment coprimeTrialProduct a len = ps)
    (hp : p.Prime) (hmin : 2000 < p) (hmax : p < 2001^2)
    (hl : a ≤ p) (hu : p < a+len) : p ∈ ps := by
  rw [← he]
  simp only [coprimePrimeSegment,List.mem_filter,List.mem_range'_1,decide_eq_true_eq]
  refine ⟨⟨hl,hu⟩,?_⟩
  rw [← coprimeTrialProduct_eq]
  exact (coprime_small_prime_product_iff coprimeTrialPrimes_covers (by decide) hmin hmax).mpr hp

theorem count_from_segment_list {a b cap : ℕ} (ps : List ℕ) (hb : b ≤ 300000)
    (cover : ∀ p, a < p → p ≤ b → p.Prime → p ∈ ps)
    (count : (ps.filter (fun p => decide (a < p ∧ p ≤ b))).length ≤ cap) :
    (companionPrimeBlock a b).length ≤ cap := by
  rw [companionPrimeBlock_length (by omega)]
  let xs := ps.filter (fun p => decide (a < p ∧ p ≤ b))
  have hs : primeBlock a b ⊆ xs.toFinset := by
    intro p hp
    obtain ⟨hl,hu,hp⟩ := mem_primeBlock.mp hp
    simp only [xs,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨cover p hl hu hp,hl,hu⟩
  exact ((Finset.card_le_card hs).trans xs.toFinset_card_le).trans count

noncomputable def finiteArithmetic (r : H6TailRow) : Bool :=
  decide (4 ≤ r.a ∧ r.a ≤ r.b ∧ 0 < r.root ∧ r.root^5 ≤ r.a ∧ r.b ≤ 300000 ∧
    (r.count:ℚ)*rationalH6RawUpper r.a r.root ≤ r.upper)

theorem finite_row_of_count {r : H6TailRow} (h : finiteArithmetic r=true)
    (hc : (companionPrimeBlock r.a r.b).length ≤ r.count) : r.check=true := by
  obtain ⟨ha,hab,hr,hr5,hb,hu⟩ : 4 ≤ r.a ∧ r.a ≤ r.b ∧ 0 < r.root ∧ r.root^5 ≤ r.a ∧
    r.b ≤ 300000 ∧ (r.count:ℚ)*rationalH6RawUpper r.a r.root ≤ r.upper := of_decide_eq_true h
  unfold H6TailRow.check
  rw [Bool.and_eq_true_iff,if_pos hb]
  exact ⟨decide_eq_true ⟨ha,hab,hr,hr5⟩,decide_eq_true ⟨hc,hu⟩⟩
end TwinBrunSieve.Certificate75
