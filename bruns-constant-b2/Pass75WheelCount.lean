import Pass75Rows
import Mathlib.Data.Nat.Prime.Factorial

namespace TwinBrunSieve.Certificate75

private def witnessWheel : ℕ := 4711930799906184953162487834760260422020574773409675520188634839616415335845034221205289256705544681972439104097777157991804380284218315038719444943990492579030720635990538452312528339864352999310398481791730017201031090

private theorem wheel_dvd : witnessWheel ∣ (541).factorial := by decide +kernel

def candidateCount (a b : ℕ) : ℕ :=
  ((List.range' (a+1) (b-a)).filter (fun p => decide (p.Coprime witnessWheel))).length

theorem candidate_count_upper {a b : ℕ} (ha : 541 ≤ a) (hb : b ≤ 300000) :
    (companionPrimeBlock a b).length ≤ candidateCount a b := by
  rw [companionPrimeBlock_length (by omega)]
  let xs := (List.range' (a+1) (b-a)).filter (fun p => decide (p.Coprime witnessWheel))
  have hs : primeBlock a b ⊆ xs.toFinset := by
    intro p hp
    obtain ⟨hl,hu,hp⟩ := mem_primeBlock.mp hp
    have hc : p.Coprime (541).factorial := by
      rw [Nat.coprime_factorial_iff hp.ne_one,hp.minFac_eq]
      omega
    simp only [xs,List.mem_toFinset,List.mem_filter,List.mem_range'_1,decide_eq_true_eq]
    exact ⟨⟨by omega,by omega⟩,hc.coprime_dvd_right wheel_dvd⟩
  exact (Finset.card_le_card hs).trans xs.toFinset_card_le

noncomputable def quickRow (r : H6TailRow) : Bool :=
  decide (541 ≤ r.a ∧ r.a ≤ r.b ∧ 0 < r.root ∧ r.root^5 ≤ r.a) &&
  if r.b ≤ 300000 then
    decide (candidateCount r.a r.b ≤ r.count ∧
      (r.count:ℚ)*rationalH6RawUpper r.a r.root ≤ r.upper)
  else r.check

private theorem quickRow_sound {r : H6TailRow} (h : quickRow r=true) : r.check=true := by
  rw [quickRow,Bool.and_eq_true_iff] at h
  have hk : 541 ≤ r.a ∧ r.a ≤ r.b ∧ 0 < r.root ∧ r.root^5 ≤ r.a := of_decide_eq_true h.1
  by_cases hb : r.b ≤ 300000
  · have hc : candidateCount r.a r.b ≤ r.count ∧
        (r.count:ℚ)*rationalH6RawUpper r.a r.root ≤ r.upper :=
      of_decide_eq_true (by simpa only [if_pos hb] using h.2)
    unfold H6TailRow.check
    rw [Bool.and_eq_true_iff,if_pos hb]
    exact ⟨decide_eq_true ⟨by omega,hk.2⟩,
      decide_eq_true ⟨(candidate_count_upper hk.1 hb).trans hc.1,hc.2⟩⟩
  · simpa only [if_neg hb] using h.2

noncomputable def quickCheck (a b : ℕ) : List H6TailRow → Bool
  | [] => decide (a=b)
  | r::rs => decide (a=r.a) && quickRow r && quickCheck r.b b rs

theorem from_quickCheck {a b : ℕ} {rs : List H6TailRow} (h : quickCheck a b rs=true) :
    h6TailRowsCheck a b rs=true := by
  induction rs generalizing a with
  | nil => exact h
  | cons r rs ih =>
    have h1 := Bool.and_eq_true_iff.mp h
    have h2 := Bool.and_eq_true_iff.mp h1.1
    exact h6TailRowsCheck_cons (of_decide_eq_true h2.1) (quickRow_sound h2.2) (ih h1.2)

end TwinBrunSieve.Certificate75
