import TwinJacobsthal.Overnight60AffineHits
import TwinJacobsthal.CoverSearch

namespace TwinJacobsthal.Overnight60
open scoped BigOperators
noncomputable section

/-- Pad each bounded residue set to exactly two distinct canonical classes. -/
theorem pad_two_residue_sets (P : Finset ℕ) (hP : ∀ p ∈ P, 2 ≤ p)
    (B : ℕ → Finset ℕ) (hB : ∀ p ∈ P, ∀ a ∈ B p, a < p)
    (hcard : ∀ p ∈ P, (B p).card ≤ 2) :
    ∃ A : ℕ → Finset ℕ, ∀ p ∈ P,
      B p ⊆ A p ∧ (∀ a ∈ A p, a < p) ∧ (A p).card = 2 := by
  classical
  have hh (p : ℕ) : ∃ A : Finset ℕ, p ∈ P →
      B p ⊆ A ∧ (∀ a ∈ A, a < p) ∧ A.card = 2 := by
    by_cases hp : p ∈ P
    · have hb : B p ⊆ Finset.range p := fun a ha => Finset.mem_range.mpr (hB p hp a ha)
      obtain ⟨A, hBA, hAP, hA⟩ := Finset.exists_subsuperset_card_eq hb (hcard p hp)
        (show 2 ≤ (Finset.range p).card by simpa using hP p hp)
      exact ⟨A, fun _ => ⟨hBA, fun a ha => Finset.mem_range.mp (hAP ha), hA⟩⟩
    · exact ⟨∅, fun hp' => (hp hp').elim⟩
  choose A hA using hh
  exact ⟨A, hA⟩

/-- A finite small-prime survivor set. -/
def smallSieveSurvivors (P : Finset ℕ) (B : ℕ → Finset ℕ) (L : ℕ) : Finset ℕ :=
  (Finset.range L).filter fun n => ∀ p ∈ P, n % p ∉ B p

/-- A cover of all remaining survivors is bounded by the sum of its residue fibers. -/
theorem sifted_survivors_card_le_sum_of_cover (P Q : Finset ℕ)
    (B C : ℕ → Finset ℕ) (L : ℕ)
    (hcover : ∀ n ∈ smallSieveSurvivors P B L, ∃ q ∈ Q, n % q ∈ C q) :
    (smallSieveSurvivors P B L).card ≤
      ∑ q ∈ Q, ∑ a ∈ C q, (siftedResidueFiber P B L q a).card := by
  have hs : smallSieveSurvivors P B L ⊆
      Q.biUnion (fun q => (C q).biUnion (fun a => siftedResidueFiber P B L q a)) := by
    intro n hn
    obtain ⟨q, hq, ha⟩ := hcover n hn
    apply Finset.mem_biUnion.mpr
    refine ⟨q, hq, Finset.mem_biUnion.mpr ⟨n % q, ha, ?_⟩⟩
    obtain ⟨hnL, hnB⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hnL, rfl, hnB⟩
  apply (Finset.card_le_card hs).trans
  apply Finset.card_biUnion_le.trans
  exact Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le)

theorem sifted_survivors_card_le_uniform_of_cover (P Q : Finset ℕ)
    (B C : ℕ → Finset ℕ) (L : ℕ) {U : ℝ} (hU : 0 ≤ U)
    (hcover : ∀ n ∈ smallSieveSurvivors P B L, ∃ q ∈ Q, n % q ∈ C q)
    (hcard : ∀ q ∈ Q, (C q).card ≤ 2)
    (hfiber : ∀ q ∈ Q, ∀ a ∈ C q, ((siftedResidueFiber P B L q a).card : ℝ) ≤ U) :
    ((smallSieveSurvivors P B L).card : ℝ) ≤ 2 * (Q.card : ℝ) * U := by
  have hn : ((smallSieveSurvivors P B L).card : ℝ) ≤
      ∑ q ∈ Q, ∑ a ∈ C q, ((siftedResidueFiber P B L q a).card : ℝ) := by
    exact_mod_cast sifted_survivors_card_le_sum_of_cover P Q B C L hcover
  apply hn.trans
  calc
    (∑ q ∈ Q, ∑ a ∈ C q, ((siftedResidueFiber P B L q a).card : ℝ)) ≤
        ∑ q ∈ Q, (2 : ℝ) * U := by
      apply Finset.sum_le_sum
      intro q hq
      calc
        (∑ a ∈ C q, ((siftedResidueFiber P B L q a).card : ℝ)) ≤ ∑ a ∈ C q, U :=
          Finset.sum_le_sum (fun a ha => hfiber q hq a ha)
        _ = ((C q).card : ℝ) * U := by simp
        _ ≤ 2 * U := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard q hq) hU
    _ = 2 * (Q.card : ℝ) * U := by simp; ring

/-- A survivor for every bounded pair of residue classes excludes a cover of length `L`.
The conversion from integer residue labels to canonical natural residues is explicit
through `natCoversOn_range_iff`. -/
theorem maxCover_lt_of_canonical_survivors {ps : List ℕ} (hps : PrimeSupport ps)
    (L : ℕ)
    (hsurv : ∀ B : ℕ → Finset ℕ,
      (∀ p ∈ ps.toFinset, ∀ a ∈ B p, a < p) →
      (∀ p ∈ ps.toFinset, (B p).card ≤ 2) →
      ∃ n : ℕ, n < L ∧ ∀ p ∈ ps.toFinset, n % p ∉ B p) :
    maxCover ps < L := by
  classical
  by_contra hn
  have hL : L ≤ maxCover ps := Nat.le_of_not_gt hn
  have hcov : ZeroBasedCoverable ps (maxCover ps) := by
    rw [← omegaTwo_eq_maxCover]
    exact omegaTwo_attained ps
  obtain ⟨U, V, _, hc⟩ := (natCoversOn_range_iff hps (maxCover ps)).mpr hcov
  let B : ℕ → Finset ℕ := fun p => {U p % p, V p % p}
  have hbounded : ∀ p ∈ ps.toFinset, ∀ a ∈ B p, a < p := by
    intro p hp a ha
    have hp' : 0 < p := (hps.2 p (List.mem_toFinset.mp hp)).pos
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact Nat.mod_lt _ hp'
    · have ha' : a = V p % p := Finset.mem_singleton.mp ha
      rw [ha']
      exact Nat.mod_lt _ hp'
  have hcard : ∀ p ∈ ps.toFinset, (B p).card ≤ 2 := by
    intro p _
    exact Finset.card_le_two
  obtain ⟨n, hnL, hnB⟩ := hsurv B hbounded hcard
  obtain ⟨p, hp, hh⟩ := hc n (List.mem_range.mpr (hnL.trans_le hL))
  apply hnB p (List.mem_toFinset.mpr hp)
  simpa only [B, Finset.mem_insert, Finset.mem_singleton] using hh

end
end TwinJacobsthal.Overnight60
