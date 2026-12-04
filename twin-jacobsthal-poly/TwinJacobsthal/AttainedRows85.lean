import TwinJacobsthal.ExactRowReduction85
import TwinJacobsthal.PrimePoolSearch

namespace TwinJacobsthal

/-- A uniform finite ceiling depending only on the number of eligible primes. -/
theorem exists_uniform_cover_ceiling (k : ℕ) : ∃ B : ℕ, ∀ ps : List ℕ,
    PrimeSupport ps → ps.length = k → (∀ p ∈ ps, 5 ≤ p) → maxCover ps + 1 ≤ B := by
  induction k with
  | zero =>
    exact ⟨1, fun ps hp hn _ => by
      have := (maxCover_coverable (ps := ps)).lt_period hp
      simp_all⟩
  | succ k ih =>
    obtain ⟨B,hB⟩ := ih
    let w := 2*(k+1)+1
    refine ⟨w*(B+1),?_⟩
    intro ps hp hn h5
    by_cases hs : ∃ p ∈ ps, p < w
    · obtain ⟨p,hm,hl⟩ := hs
      have hq := hp.erase p
      have hq5 : ∀ q ∈ ps.erase p, 5 ≤ q := fun q h => h5 q (List.mem_of_mem_erase h)
      have hb := hB (ps.erase p) hq (by rw [List.length_erase_of_mem hm,hn]; omega) hq5
      have hd := pairedBound_insert_prime hq (by intro h; have := hq5 2 h; omega)
        (hp.2 p hm) hp.1.not_mem_erase (pairedExact_maxCover_add_one hq).1
      rw [List.prod_cons, List.prod_erase hm] at hd
      exact ((pairedExact_maxCover_add_one hp).2 _ hd).trans
        (Nat.mul_le_mul hl.le (by omega))
    · have hlarge : ∀ p ∈ ps, w ≤ p := by
        intro p hm
        by_contra! h
        exact hs ⟨p,hm,h⟩
      have hx : maxCover ps < w := by
        by_contra! h
        have hc : Coverable ps w := maxCover_coverable.mono h
        have ht := (natCoversOn_range_iff hp w).mpr ((zeroBasedCoverable_iff ps w).mpr hc)
        have hh := ht.card_le_of_large hlarge (fun x h => List.mem_range.mp h)
        rw [List.toFinset_card_of_nodup (List.nodup_range), List.length_range, hn] at hh
        dsimp [w] at hh
        omega
      have hstep := Nat.mul_le_mul_left w (by omega : 1 ≤ B+1)
      rw [Nat.mul_one] at hstep
      exact (Nat.succ_le_of_lt hx).trans hstep

/-- Eligible supports exist with arbitrarily many distinct primes. -/
theorem exists_five_support_of_length (k : ℕ) : ∃ ps : List ℕ,
    PrimeSupport ps ∧ ps.length = k ∧ ∀ p ∈ ps, 5 ≤ p := by
  induction k with
  | zero => exact ⟨[],by decide,rfl,by simp⟩
  | succ k ih =>
    obtain ⟨ps,hp,hl,h5⟩ := ih
    obtain ⟨p,hle,hprime⟩ := Nat.exists_infinite_primes (ps.toFinset.sup id + 5)
    have hn : p ∉ ps := by
      intro hm
      have hh : p ≤ ps.toFinset.sup id := Finset.le_sup (f := id) (List.mem_toFinset.mpr hm)
      omega
    exact ⟨p::ps,hp.cons_prime hprime hn,by simp [hl],by
      intro q hm
      rcases List.mem_cons.mp hm with rfl | h
      · omega
      · exact h5 q h⟩

/-- The global maximum over supports of a given size is always attained. -/
theorem exists_coverExactAtLeastFive (k : ℕ) : ∃ a, CoverExactAtLeastFive k a := by
  classical
  obtain ⟨B,hB⟩ := exists_uniform_cover_ceiling k
  obtain ⟨qs,hq,hl,h5⟩ := exists_five_support_of_length k
  let P := fun c => ∃ ps : List ℕ, PrimeSupport ps ∧ ps.length = k ∧
    (∀ p ∈ ps, 5 ≤ p) ∧ maxCover ps = c
  have hw : P (maxCover qs) := ⟨qs,hq,hl,h5,rfl⟩
  have hb := hB qs hq hl h5
  refine ⟨Nat.findGreatest P B,?_,Nat.findGreatest_spec (by omega : maxCover qs ≤ B) hw⟩
  intro ps hp hn h
  have := hB ps hp hn h
  exact Nat.le_findGreatest (by omega : maxCover ps ≤ B)
    (show P (maxCover ps) from ⟨ps,hp,hn,h,rfl⟩)

/-- Simultaneous attained maxima, with no external finiteness assumptions. -/
theorem exists_consecutive_exact_row (k : ℕ) : ∃ a b c,
    CoverExactAtLeastFive k a ∧ CoverExactAtLeastFive (k+1) b ∧
    CoverExactAtLeastFive (k+2) c ∧ CoverExactOdd (k+1) (max b (3*a+2)) ∧
    GeneralPairedExact (k+2) (max (c+1) (max (3*(b+1)) (6*(a+1)))) := by
  obtain ⟨a,ha⟩ := exists_coverExactAtLeastFive k
  obtain ⟨b,hb⟩ := exists_coverExactAtLeastFive (k+1)
  obtain ⟨c,hc⟩ := exists_coverExactAtLeastFive (k+2)
  exact ⟨a,b,c,ha,hb,hc,coverExactOdd_of_consecutive ha hb,
    generalPairedExact_of_consecutive ha hb hc⟩

end TwinJacobsthal
