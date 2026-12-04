import TwinBrunSieve.TwinPrimeCenters
import BrunTitchmarsh.PrimePinning

/-! Exact twin-prime interval bookkeeping. All statements in this module are
unconditional; the analytic majorant enters only in the later sieve module. -/
namespace TwinBrunSieve
open Set

/-- Lower members p of prime pairs (p,p+2), with x < p <= x+y. -/
noncomputable def twinPrimeInterval (x y : ℝ) : Finset ℕ := by
  classical
  exact (BrunTitchmarsh.primeInterval x y).filter (fun p => (p+2).Prime)

theorem mem_twinPrimeInterval {x y : ℝ} {p : ℕ} :
    p ∈ twinPrimeInterval x y ↔
      p.Prime ∧ (p+2).Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x+y := by
  classical
  simp only [twinPrimeInterval, Finset.mem_filter, BrunTitchmarsh.mem_primeInterval]
  tauto

theorem twinPrime_ge_three {p : ℕ} (hp : p.Prime) (hp2 : (p+2).Prime) : 3 ≤ p := by
  have h := hp.two_le
  by_contra hn
  have he : p = 2 := by omega
  norm_num [he] at hp2

theorem twinPrime_eq_three_or_ge_five {p : ℕ} (hp : p.Prime) (hp2 : (p+2).Prime) :
    p = 3 ∨ 5 ≤ p := by
  have h := twinPrime_ge_three hp hp2
  by_contra hn
  have he : p = 4 := by omega
  norm_num [he] at hp

noncomputable def twinPrimeCount (x : ℝ) : ℕ := (twinPrimeInterval 0 x).card

theorem twinPrimeInterval_eq_sdiff {x y : ℝ} (hx : 0 ≤ x) :
    twinPrimeInterval x y = twinPrimeInterval 0 (x+y) \ twinPrimeInterval 0 x := by
  classical
  ext p
  simp only [Finset.mem_sdiff, mem_twinPrimeInterval, zero_add]
  constructor
  · rintro ⟨hp,hp2,hx',hu⟩
    exact ⟨⟨hp,hp2,hx.trans_lt hx',hu⟩,by rintro ⟨_,_,_,hl⟩; linarith⟩
  · rintro ⟨⟨hp,hp2,h0,hu⟩,hn⟩
    exact ⟨hp,hp2,by by_contra h; exact hn ⟨hp,hp2,h0,le_of_not_gt h⟩,hu⟩

theorem twinPrimeCount_difference {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    twinPrimeCount (x+y)-twinPrimeCount x = (twinPrimeInterval x y).card := by
  rw [twinPrimeInterval_eq_sdiff hx, Finset.card_sdiff]
  · rfl
  · intro p hp
    obtain ⟨h1,h2,h3,h4⟩ := mem_twinPrimeInterval.mp hp
    exact mem_twinPrimeInterval.mpr ⟨h1,h2,h3,by linarith⟩

noncomputable def smallTwinPrimeInterval (x y Q : ℝ) : Finset ℕ := by
  classical
  exact (twinPrimeInterval x y).filter (fun p => 5 ≤ p ∧ (p : ℝ) ≤ Q)

noncomputable def largeTwinPrimeInterval (x y Q : ℝ) : Finset ℕ := by
  classical
  exact (twinPrimeInterval x y).filter (fun p => Q < (p : ℝ))

theorem mem_smallTwinPrimeInterval {x y Q : ℝ} {p : ℕ} :
    p ∈ smallTwinPrimeInterval x y Q ↔
      p ∈ twinPrimeInterval x y ∧ 5 ≤ p ∧ (p : ℝ) ≤ Q := by
  classical
  simp only [smallTwinPrimeInterval,Finset.mem_filter]

theorem mem_largeTwinPrimeInterval {x y Q : ℝ} {p : ℕ} :
    p ∈ largeTwinPrimeInterval x y Q ↔ p ∈ twinPrimeInterval x y ∧ Q < (p : ℝ) := by
  classical
  simp only [largeTwinPrimeInterval,Finset.mem_filter]

theorem twinPrimeInterval_card_partition {x y Q : ℝ} (hQ : 3 ≤ Q) :
    (twinPrimeInterval x y).card =
      (if x < 3 ∧ 3 ≤ x+y then 1 else 0) +
      (smallTwinPrimeInterval x y Q).card + (largeTwinPrimeInterval x y Q).card := by
  classical
  let s := twinPrimeInterval x y
  have hsmall : s.filter (fun p : ℕ => (p : ℝ) ≤ Q) =
      (s.filter (fun p => p=3)) ∪ smallTwinPrimeInterval x y Q := by
    ext p
    simp only [Finset.mem_filter,Finset.mem_union,mem_smallTwinPrimeInterval]
    constructor
    · rintro ⟨hp,hpQ⟩
      obtain h3 | h5 := twinPrime_eq_three_or_ge_five
        (mem_twinPrimeInterval.mp hp).1 (mem_twinPrimeInterval.mp hp).2.1
      · exact Or.inl ⟨hp,h3⟩
      · exact Or.inr ⟨hp,h5,hpQ⟩
    · rintro (⟨hp,rfl⟩ | ⟨hp,_,hpQ⟩)
      · exact ⟨hp,by simpa using hQ⟩
      · exact ⟨hp,hpQ⟩
  have hdis : Disjoint (s.filter (fun p => p=3)) (smallTwinPrimeInterval x y Q) := by
    apply Finset.disjoint_left.mpr
    intro p hp hs
    have h3 := (Finset.mem_filter.mp hp).2
    have h5 := (mem_smallTwinPrimeInterval.mp hs).2.1
    omega
  have hthree : (s.filter (fun p => p=3)).card =
      if x < 3 ∧ 3 ≤ x+y then 1 else 0 := by
    norm_num [s,Finset.filter_eq',mem_twinPrimeInterval]
    split_ifs <;> simp
  have hsplit := Finset.filter_card_add_filter_neg_card_eq_card (s:=s) (p:=fun p : ℕ => (p : ℝ) ≤ Q)
  rw [hsmall,Finset.card_union_of_disjoint hdis,hthree] at hsplit
  simpa only [not_le,largeTwinPrimeInterval] using hsplit.symm

theorem smallTwinPrimeInterval_eq_empty {x y Q : ℝ} (hx : Q ≤ x) :
    smallTwinPrimeInterval x y Q = ∅ := by
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro p hp
  obtain ⟨hp,_,hpQ⟩ := mem_smallTwinPrimeInterval.mp hp
  have hxp := (mem_twinPrimeInterval.mp hp).2.2.1
  linarith

theorem twinPrimeInterval_card_eq_large {x y Q : ℝ} (hQ : 3 ≤ Q) (hx : Q ≤ x) :
    (twinPrimeInterval x y).card = (largeTwinPrimeInterval x y Q).card := by
  rw [twinPrimeInterval_card_partition hQ,smallTwinPrimeInterval_eq_empty hx]
  have hn : ¬ (x < 3 ∧ 3 ≤ x+y) := by intro h; linarith [h.1]
  simp [hn]

noncomputable def twinCenterStart (x : ℝ) : ℤ := ⌊(x+1)/6⌋+1
noncomputable def twinCenterEnd (x y : ℝ) : ℤ := ⌊(x+y+1)/6⌋
noncomputable def twinCenterSpan (x y : ℝ) : ℝ := twinCenterEnd x y-twinCenterStart x

theorem twinPrimeCenter_mem_interval {x y : ℝ} {p : ℕ}
    (hp : p ∈ twinPrimeInterval x y) (h3 : 3 < p) :
    twinCenterStart x ≤ twinPrimeCenter p ∧ twinPrimeCenter p ≤ twinCenterEnd x y := by
  obtain ⟨hp,hp2,hl,hu⟩ := mem_twinPrimeInterval.mp hp
  have he : 6*(twinPrimeCenter p : ℝ)-1 = p := by
    exact_mod_cast (twinPrimeCenter_equations hp hp2 h3).1
  exact (modSix_floor_membership x y (twinPrimeCenter p)).mp (by rw [he]; exact ⟨hl,hu⟩)

theorem twinCenterSpan_lt (x y : ℝ) : twinCenterSpan x y < y/6 := by
  simpa only [twinCenterSpan,twinCenterStart,twinCenterEnd,Int.cast_add,Int.cast_one] using
    modSix_span_lt x y

theorem twinCenterSpan_nonneg {x y Q : ℝ} (hQ : 3 ≤ Q)
    (hs : (largeTwinPrimeInterval x y Q).Nonempty) : 0 ≤ twinCenterSpan x y := by
  obtain ⟨p,hp⟩ := hs
  obtain ⟨hp,hpQ⟩ := mem_largeTwinPrimeInterval.mp hp
  have hp3 : 3 < p := by exact_mod_cast hQ.trans_lt hpQ
  have he := twinPrimeCenter_mem_interval hp hp3
  have h : twinCenterStart x ≤ twinCenterEnd x y := he.1.trans he.2
  unfold twinCenterSpan
  exact sub_nonneg.mpr (Int.cast_le.mpr h)

theorem twinPrimeCenter_mem_compressed {x y : ℝ} {p : ℕ}
    (hp : p ∈ twinPrimeInterval x y) (h3 : 3 < p) :
    (twinPrimeCenter p : ℝ) ∈ Icc (twinCenterStart x : ℝ)
      ((twinCenterStart x : ℝ)+twinCenterSpan x y) := by
  have he := twinPrimeCenter_mem_interval hp h3
  simp only [twinCenterSpan,add_sub_cancel] 
  exact ⟨Int.cast_le.mpr he.1,Int.cast_le.mpr he.2⟩

end TwinBrunSieve
