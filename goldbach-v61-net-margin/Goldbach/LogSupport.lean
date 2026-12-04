import Goldbach.LogDP

/-! Identification of the exact convolution with weighted prime supports,
followed by the certified logarithmic projections. This is a finite-support
sieve certificate; no asymptotic envelope is assumed.
-/
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace LogDP

def binWeight (P : Finset ℕ) (k : ℕ → ℕ) (h : ℕ → ℝ) (b : ℕ) : ℝ :=
  ∑ d ∈ P.powerset, if (∑ p ∈ d, k p) = b then ∏ p ∈ d, h p else 0

def binnedPrefix (P : Finset ℕ) (k : ℕ → ℕ) (h : ℕ → ℝ) (B : ℕ) : ℝ :=
  ∑ d ∈ P.powerset, if (∑ p ∈ d, k p) ≤ B then ∏ p ∈ d, h p else 0

def supportSum (P : Finset ℕ) (h : ℕ → ℝ) (W : ℝ) : ℝ :=
  ∑ d ∈ P.powerset, if (∏ p ∈ d, (p : ℝ)) ≤ W then ∏ p ∈ d, h p else 0

theorem binWeight_empty (k : ℕ → ℕ) (h : ℕ → ℝ) (b : ℕ) :
    binWeight ∅ k h b = if b=0 then 1 else 0 := by
  simp [binWeight, eq_comm]

theorem binWeight_insert {P : Finset ℕ} {p : ℕ} (hp : p ∉ P)
    (k : ℕ → ℕ) (h : ℕ → ℝ) (b : ℕ) :
    binWeight (insert p P) k h b = binWeight P k h b +
      if k p ≤ b then h p * binWeight P k h (b-k p) else 0 := by
  unfold binWeight
  rw [Finset.sum_powerset_insert hp]
  congr 1
  have hnot : ∀ d ∈ P.powerset, p ∉ d := by
    intro d hd hpd
    exact hp (Finset.mem_powerset.mp hd hpd)
  by_cases hkb : k p ≤ b
  · rw [if_pos hkb, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    rw [Finset.sum_insert (hnot d hd), Finset.prod_insert (hnot d hd)]
    by_cases he : (∑ q ∈ d, k q) = b-k p
    · have he' : k p + (∑ q ∈ d, k q) = b := by omega
      simp only [if_pos he', if_pos he]
    · have he' : ¬ k p + (∑ q ∈ d, k q) = b := by omega
      simp [he, he']
  · rw [if_neg hkb]
    apply Finset.sum_eq_zero
    intro d hd
    rw [Finset.sum_insert (hnot d hd)]
    have he : ¬ k p + (∑ q ∈ d, k q) = b := by omega
    simp [he]

def factors (ps : List ℕ) (k : ℕ → ℕ) (n d : ℕ → ℤ) : List Factor :=
  ps.map (fun p => ⟨k p, n p, d p⟩)

theorem exactBins_eq_binWeight (ps : List ℕ) (hps : ps.Nodup)
    (k : ℕ → ℕ) (n d : ℕ → ℤ) (b : ℕ) :
    exactBins (factors ps k n d) b =
      binWeight ps.toFinset k (fun p => (n p : ℝ)/(d p : ℝ)) b := by
  induction ps generalizing b with
  | nil => simp [factors, exactBins, binWeight_empty]
  | cons p ps ih =>
    have hp : p ∉ ps.toFinset := by simpa using (List.nodup_cons.mp hps).1
    have htail := (List.nodup_cons.mp hps).2
    simp only [factors, List.map_cons, exactBins, exactStep, coeff,
      List.toFinset_cons, binWeight_insert hp]
    rw [show exactBins (List.map (fun p => Factor.mk (k p) (n p) (d p)) ps) b =
      binWeight ps.toFinset k (fun p => (n p : ℝ)/(d p : ℝ)) b from ih htail b]
    by_cases hb : k p ≤ b
    · simp only [hb, if_true]
      rw [show exactBins (List.map (fun p => Factor.mk (k p) (n p) (d p)) ps) (b-k p) =
        binWeight ps.toFinset k (fun p => (n p : ℝ)/(d p : ℝ)) (b-k p) from ih htail _]
    · simp [hb]

theorem sum_binWeight (P : Finset ℕ) (k : ℕ → ℕ) (h : ℕ → ℝ) (B : ℕ) :
    (∑ b ∈ Finset.range (B+1), binWeight P k h b) = binnedPrefix P k h B := by
  unfold binWeight binnedPrefix
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  simp [Finset.sum_ite_eq, Nat.lt_succ_iff]

theorem binnedPrefix_lower (P : Finset ℕ) (k : ℕ → ℕ) (h : ℕ → ℝ)
    {δ W : ℝ} {B : ℕ} (hδ : 0 ≤ δ) (hW : 0 < W)
    (hp : ∀ p ∈ P, 0 < p) (hh : ∀ p ∈ P, 0 ≤ h p)
    (hk : ∀ p ∈ P, Real.log (p : ℝ) ≤ δ*(k p : ℝ))
    (hB : δ*(B : ℝ) ≤ Real.log W) :
    binnedPrefix P k h B ≤ supportSum P h W := by
  unfold binnedPrefix supportSum
  apply Finset.sum_le_sum
  intro d hd
  have hdP := Finset.mem_powerset.mp hd
  have hw : 0 ≤ ∏ p ∈ d, h p := Finset.prod_nonneg (fun p hp' => hh p (hdP hp'))
  by_cases hb : ∑ p ∈ d, k p ≤ B
  · have hcut := lower_log_projection d k hδ hW (fun p hp' => hp p (hdP hp'))
      (fun p hp' => hk p (hdP hp')) hb hB
    simp [hb, hcut]
  · simp only [hb, if_false]
    split_ifs <;> linarith

theorem binnedPrefix_upper (P : Finset ℕ) (k : ℕ → ℕ) (h : ℕ → ℝ)
    {δ W : ℝ} {B : ℕ} (hδ : 0 < δ)
    (hp : ∀ p ∈ P, 0 < p) (hh : ∀ p ∈ P, 0 ≤ h p)
    (hk : ∀ p ∈ P, δ*(k p : ℝ) ≤ Real.log (p : ℝ))
    (hB : Real.log W ≤ δ*(B : ℝ)) :
    supportSum P h W ≤ binnedPrefix P k h B := by
  unfold binnedPrefix supportSum
  apply Finset.sum_le_sum
  intro d hd
  have hdP := Finset.mem_powerset.mp hd
  have hw : 0 ≤ ∏ p ∈ d, h p := Finset.prod_nonneg (fun p hp' => hh p (hdP hp'))
  by_cases hc : (∏ p ∈ d, (p : ℝ)) ≤ W
  · have hb := upper_log_projection d k hδ (fun p hp' => hp p (hdP hp'))
      (fun p hp' => hk p (hdP hp')) hc hB
    simp [hb, hc]
  · simp only [hc, if_false]
    split_ifs <;> linarith

/-- The complete lower certificate: integer recurrence -> exact bins -> cutoff sum.
The log-bin bounds are explicit hypotheses, not assumed facts about a library log call. -/
theorem lower_certificate (s : ℤ) (hs : 0 < s) (ps : List ℕ) (hps : ps.Nodup)
    (k : ℕ → ℕ) (n d : ℕ → ℤ) {δ W : ℝ} {B : ℕ}
    (hnd : ∀ p ∈ ps, 0 ≤ n p ∧ 0 < d p)
    (hp : ∀ p ∈ ps, 0 < p) (hδ : 0 ≤ δ) (hW : 0 < W)
    (hk : ∀ p ∈ ps, Real.log (p : ℝ) ≤ δ*(k p : ℝ))
    (hB : δ*(B : ℝ) ≤ Real.log W) :
    ((∑ b ∈ Finset.range (B+1), lowerBins s (factors ps k n d) b : ℤ) : ℝ) /
      (s : ℝ) ≤ supportSum ps.toFinset (fun p => (n p : ℝ)/(d p : ℝ)) W := by
  have hv : ∀ f ∈ factors ps k n d, Valid f := by
    intro f hf
    obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hf
    exact hnd p hp'
  have hc := (prefix_sandwich s (factors ps k n d) hv B).1
  simp_rw [exactBins_eq_binWeight ps hps k n d] at hc
  rw [sum_binWeight] at hc
  have ht := binnedPrefix_lower ps.toFinset k (fun p => (n p : ℝ)/(d p : ℝ)) hδ hW
    (fun p hp' => hp p (List.mem_toFinset.mp hp'))
    (fun p hp' => div_nonneg (by exact_mod_cast (hnd p (List.mem_toFinset.mp hp')).1)
      (by exact_mod_cast (hnd p (List.mem_toFinset.mp hp')).2.le))
    (fun p hp' => hk p (List.mem_toFinset.mp hp')) hB
  apply le_trans _ ht
  apply (div_le_iff₀ (by exact_mod_cast hs)).2
  simpa only [mul_comm] using hc

theorem upper_certificate (s : ℤ) (hs : 0 < s) (ps : List ℕ) (hps : ps.Nodup)
    (k : ℕ → ℕ) (n d : ℕ → ℤ) {δ W : ℝ} {B : ℕ}
    (hnd : ∀ p ∈ ps, 0 ≤ n p ∧ 0 < d p)
    (hp : ∀ p ∈ ps, 0 < p) (hδ : 0 < δ)
    (hk : ∀ p ∈ ps, δ*(k p : ℝ) ≤ Real.log (p : ℝ))
    (hB : Real.log W ≤ δ*(B : ℝ)) :
    supportSum ps.toFinset (fun p => (n p : ℝ)/(d p : ℝ)) W ≤
      ((∑ b ∈ Finset.range (B+1), upperBins s (factors ps k n d) b : ℤ) : ℝ) /
        (s : ℝ) := by
  have hv : ∀ f ∈ factors ps k n d, Valid f := by
    intro f hf
    obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hf
    exact hnd p hp'
  have hc := (prefix_sandwich s (factors ps k n d) hv B).2
  simp_rw [exactBins_eq_binWeight ps hps k n d] at hc
  rw [sum_binWeight] at hc
  have ht := binnedPrefix_upper ps.toFinset k (fun p => (n p : ℝ)/(d p : ℝ)) hδ
    (fun p hp' => hp p (List.mem_toFinset.mp hp'))
    (fun p hp' => div_nonneg (by exact_mod_cast (hnd p (List.mem_toFinset.mp hp')).1)
      (by exact_mod_cast (hnd p (List.mem_toFinset.mp hp')).2.le))
    (fun p hp' => hk p (List.mem_toFinset.mp hp')) hB
  apply ht.trans
  apply (le_div_iff₀ (by exact_mod_cast hs)).2
  simpa only [mul_comm] using hc

end LogDP
end Goldbach
