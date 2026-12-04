import TwinJacobsthal.CRTCounting
import TwinJacobsthal.SieveDiscrepancy

namespace TwinJacobsthal
open scoped BigOperators

abbrev SieveInterval (L : ℕ) (base : ℕ → Prop) := {x : Fin L // base x.val}

def intervalBadResidues (L : ℕ) (base : ℕ → Prop) [DecidablePred base]
    (A : ℕ → Finset ℕ) (p : ℕ) : Finset (SieveInterval L base) :=
  Finset.univ.filter fun x => x.val.val % p ∈ A p

/-- Converting a finite interval subtype back to the usual natural-number count. -/
theorem sieveInterval_filter_card (L : ℕ) (base pred : ℕ → Prop)
    [DecidablePred base] [DecidablePred pred] :
    (Finset.univ.filter (fun x : SieveInterval L base => pred x.val.val)).card =
      ((Finset.range L).filter fun t => base t ∧ pred t).card := by
  apply Finset.card_bij (fun x _ => x.val.val)
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr x.val.isLt,
      x.property, (Finset.mem_filter.mp hx).2⟩
  · intro x _ y _ he
    exact Subtype.ext (Fin.ext he)
  · intro t ht
    obtain ⟨htL, hb, hp⟩ := Finset.mem_filter.mp ht
    let x : SieveInterval L base := ⟨⟨t, Finset.mem_range.mp htL⟩, hb⟩
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩

theorem sieveInterval_card (L : ℕ) (base : ℕ → Prop) [DecidablePred base] :
    Fintype.card (SieveInterval L base) = ((Finset.range L).filter base).card := by
  simpa using sieveInterval_filter_card L base (fun _ => True)

theorem sieveInterval_true_card (L : ℕ) :
    Fintype.card (SieveInterval L (fun _ => True)) = L := by
  simp [sieveInterval_card]

theorem mem_finite_inf {α ι : Type*} [Fintype α] [DecidableEq α]
    (Q : Finset ι) (bad : ι → Finset α) (x : α) :
    x ∈ Q.inf bad ↔ ∀ p ∈ Q, x ∈ bad p := by
  classical
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert p Q hp ih => simp [Finset.inf_insert, ih]

theorem interval_inf_card (L : ℕ) (base : ℕ → Prop) [DecidablePred base]
    (T : Finset ℕ) (A : ℕ → Finset ℕ) :
    (T.inf (intervalBadResidues L base A)).card =
      ((Finset.range L).filter fun t => base t ∧ ∀ p ∈ T, t % p ∈ A p).card := by
  have he : T.inf (intervalBadResidues L base A) =
      Finset.univ.filter (fun x : SieveInterval L base => ∀ p ∈ T, x.val.val % p ∈ A p) := by
    ext x
    simp [mem_finite_inf, intervalBadResidues]
  rw [he]
  exact sieveInterval_filter_card L base (fun t => ∀ p ∈ T, t % p ∈ A p)

theorem interval_survivors_card (L : ℕ) (base : ℕ → Prop) [DecidablePred base]
    (S : Finset ℕ) (A : ℕ → Finset ℕ) :
    (sieveSurvivors Finset.univ S (intervalBadResidues L base A)).card =
      ((Finset.range L).filter fun t => base t ∧ ∀ p ∈ S, t % p ∉ A p).card := by
  have he : sieveSurvivors Finset.univ S (intervalBadResidues L base A) =
      Finset.univ.filter (fun x : SieveInterval L base => ∀ p ∈ S, x.val.val % p ∉ A p) := by
    ext x
    simp [mem_sieveSurvivors, intervalBadResidues]
  rw [he]
  exact sieveInterval_filter_card L base (fun t => ∀ p ∈ S, t % p ∉ A p)

/-- The full core discrepancy, now with all CRT intersection estimates proved. -/
theorem interval_sieve_core_discrepancy (S : Finset ℕ) (A : ℕ → Finset ℕ)
    (hpos : ∀ p ∈ S, 0 < p) (hcop : Set.Pairwise (S : Set ℕ) Nat.Coprime)
    (hcanonical : ∀ p ∈ S, ∀ a ∈ A p, a < p)
    (hne : ∀ p ∈ S, (A p).Nonempty) (hS : S.Nonempty) (L : ℕ) :
    |(((Finset.range L).filter fun t => ∀ p ∈ S, t % p ∉ A p).card : ℚ) -
      (L : ℚ) * ∏ p ∈ S, (1 - ((A p).card : ℚ)/p)| <
      (∏ p ∈ S, (1 + ((A p).card : ℚ))) - 1 := by
  have herr (T : Finset ℕ) (hT : T ∈ S.powerset) (_ : T.Nonempty) :
      |(((T.inf (intervalBadResidues L (fun _ => True) A)).card) : ℚ) -
        (Fintype.card (SieveInterval L (fun _ => True)) : ℚ) *
          ∏ p ∈ T, ((A p).card : ℚ)/p| < ∏ p ∈ T, ((A p).card : ℚ) := by
    have hTS := Finset.mem_powerset.mp hT
    rw [interval_inf_card, sieveInterval_true_card]
    simpa only [true_and] using crt_intersection_discrepancy T A
      (fun p hp => hpos p (hTS hp))
      (hcop.mono (Finset.coe_subset.mpr hTS))
      (fun p hp => hcanonical p (hTS hp)) (fun p hp => hne p (hTS hp)) L
  have h := sieve_core_discrepancy S (intervalBadResidues L (fun _ => True) A)
    (fun p => ((A p).card : ℚ)/p) (fun p => ((A p).card : ℚ)) hS herr
  rw [interval_survivors_card, sieveInterval_true_card] at h
  simpa only [true_and] using h

/-- Tail counts are bounded after sieving by a smaller core, with no assumed discrepancy lemma. -/
theorem interval_sieve_tail_discrepancy (S : Finset ℕ) (A : ℕ → Finset ℕ)
    (p : ℕ) (hpS : p ∉ S)
    (hpos : ∀ q ∈ insert p S, 0 < q)
    (hcop : Set.Pairwise ((insert p S : Finset ℕ) : Set ℕ) Nat.Coprime)
    (hcanonical : ∀ q ∈ insert p S, ∀ a ∈ A q, a < q)
    (hne : ∀ q ∈ insert p S, (A q).Nonempty) (L : ℕ) :
    |(((Finset.range L).filter fun t => t % p ∈ A p ∧ ∀ q ∈ S, t % q ∉ A q).card : ℚ) -
      ((L : ℚ) * (((A p).card : ℚ)/p)) * ∏ q ∈ S, (1 - ((A q).card : ℚ)/q)| <
      ((A p).card : ℚ) * ∏ q ∈ S, (1 + ((A q).card : ℚ)) := by
  let base : ℕ → Prop := fun t => t % p ∈ A p
  have herr (T : Finset ℕ) (hT : T ∈ S.powerset) :
      |(((T.inf (intervalBadResidues L base A)).card) : ℚ) -
        ((L : ℚ) * (((A p).card : ℚ)/p)) * ∏ q ∈ T, ((A q).card : ℚ)/q| <
        ((A p).card : ℚ) * ∏ q ∈ T, ((A q).card : ℚ) := by
    have hTS := Finset.mem_powerset.mp hT
    have hpT : p ∉ T := fun hp => hpS (hTS hp)
    have hins : insert p T ⊆ insert p S := Finset.insert_subset_insert p hTS
    have hc := crt_intersection_discrepancy (insert p T) A
      (fun q hq => hpos q (hins hq)) (hcop.mono (Finset.coe_subset.mpr hins))
      (fun q hq => hcanonical q (hins hq)) (fun q hq => hne q (hins hq)) L
    rw [Finset.prod_insert hpT, Finset.prod_insert hpT] at hc
    rw [interval_inf_card]
    simpa only [base, Finset.mem_insert, forall_eq_or_imp, mul_assoc] using hc
  have h := sieve_discrepancy_all_subsets S (intervalBadResidues L base A)
    ((L : ℚ) * (((A p).card : ℚ)/p)) ((A p).card : ℚ)
    (fun q => ((A q).card : ℚ)/q) (fun q => ((A q).card : ℚ)) herr
  rw [interval_survivors_card] at h
  exact h

end TwinJacobsthal
