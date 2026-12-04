import Pass96.Geometry

namespace Subcubic.Pass96
open Pass95 Oppermann
open scoped BigOperators

noncomputable def siftedMass (i : Fin 8) (x : ℝ) : ℝ :=
  weight i * (siftedSet (board x) (level i x)).card

noncomputable def weightedDeletion (i : Fin 8) (x : ℝ) : ℝ :=
  ∑ p ∈ primeWindow (level i x) (top i x),
    logWeight (top i x) p * (siftedSet (divisibleSet (board x) p) (level i x)).card

noncomputable def squareDeletion (i : Fin 8) (x : ℝ) : ℝ :=
  weight i * ∑ p ∈ primeSquareWindow (level i x) (U x),
    ((divisibleSet (board x) (p^2)).card : ℝ)

private noncomputable def witnesses (x : ℝ) : Finset ℕ := by
  classical
  exact (oddSquarefreeAlmostPrimeSet (board x) 2).filter (fun a => Nat.Coprime a 30030)

private theorem witnesses_coe (x : ℝ) : (witnesses x : Set ℕ) = witnessSet x := by
  classical
  ext a
  change a ∈ witnesses x ↔ _
  simp only [witnesses, oddSquarefreeAlmostPrimeSet, Finset.mem_filter, mem_powerOddInterval,
    witnessSet, Set.mem_setOf_eq]
  exact ⟨fun h => ⟨h.1.1.1, h.1.2, h.2⟩, fun h => ⟨⟨⟨h.1,h.2.1.1⟩,h.2.1⟩,h.2.2⟩⟩

theorem weighted_expression_le_witness_count {i : Fin 8} {x : ℝ} (hx : 1 ≤ x)
    (hi : inWindow i (X x)) :
    siftedMass i x - weightedDeletion i x - squareDeletion i x ≤
      weight i * (witnessSet x).ncard := by
  classical
  let A := board x
  let z := level i x
  let B := siftedSet A z
  have hz : 2 < z := lt_trans (by norm_num) (window_sifting_level i hi)
  have hX : 1 < X x := lt_of_lt_of_le (by norm_num [windowStart]) (window_start_le hi)
  have hk : 0 < kTwo i := by fin_cases i <;> norm_num [kTwo, windowTerms]
  have hy := Real.one_lt_rpow hX (one_div_pos.mpr hk)
  have hlam : 0 < weight i := by exact_mod_cast (window_arithmetic i).2.2.1
  have hid : (2 : ℝ)+1-(3-weight i) = weight i := by ring
  have hLam : 0 ≤ ((2:ℕ):ℝ)+1-(3-weight i) := by push_cast; linarith only [hlam]
  have hsub : B ⊆ A := Finset.filter_subset _ _
  have hpos : ∀ a ∈ B, 0<a := by
    intro a ha
    have h := (mem_powerOddInterval.mp (hsub ha)).1.1
    exact_mod_cast (show (0:ℝ)<a from (by linarith only [hX] : 0 < X x).trans h)
  have hb := clean_richert_sum_le_squarefree_count (A := B) (k := 2) (k₂ := 3-weight i)
    (U := U x) hz hy hLam hpos (fun _ ha => (mem_powerOddInterval.mp (hsub ha)).1.2.le)
    (fun _ ha => board_log_size hx hi (hsub ha))
  have hsame : siftedSet B z = B := by
    ext a
    simp [B, siftedSet]
  have he : cleanSiftedSet B z (U x) = cleanSiftedSet A z (U x) := by
    change removePrimeSquares (siftedSet B z) _ = removePrimeSquares B _
    rw [hsame]
  rw [he] at hb
  have ha := full_square_richert_lower (A := A) (k := 2) (k₂ := 3-weight i)
    (z := z) (U := U x) hy hLam
  have hs : oddSquarefreeAlmostPrimeSet B 2 ⊆ witnesses x := by
    intro a ha'
    obtain ⟨haB,hp⟩ := Finset.mem_filter.mp ha'
    have hsf : Sifted z a := (Finset.mem_filter.mp haB).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hsub haB,hp⟩,
      wheel_coprime_of_sifted i hi (fun p hprime hd => le_of_not_gt (fun h => hsf p hprime h hd))⟩
  have hc : ((oddSquarefreeAlmostPrimeSet B 2).card : ℝ) ≤ (witnesses x).card := by
    exact_mod_cast Finset.card_le_card hs
  simp only [Nat.cast_ofNat, hid] at hb ha
  rw [← witnesses_coe, Set.ncard_coe_Finset]
  exact (ha.trans hb).trans (mul_le_mul_of_nonneg_left hc hlam.le)

end Subcubic.Pass96
