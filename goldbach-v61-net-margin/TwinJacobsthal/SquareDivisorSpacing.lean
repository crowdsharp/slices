import TwinJacobsthal.MillsCountTransfer

namespace TwinJacobsthal
noncomputable section

/-- A finite collection of indices whose values are separated by d has at
most floor(L/d)+1 members in a closed interval of span L. -/
theorem interval_index_card_le (S : Finset ℕ) (f : ℕ → ℕ) (a L d : ℕ)
    (hd : 0 < d) (hvalues : ∀ q ∈ S, a ≤ f q ∧ f q ≤ a + L)
    (hstep : ∀ u ∈ S, ∀ v ∈ S, u ≤ v → d * (v - u) ≤ f v - f u) :
    S.card ≤ L / d + 1 := by
  by_cases hS : S.Nonempty
  · let u := S.min' hS
    have hu : u ∈ S := S.min'_mem hS
    have hsub : S ⊆ Finset.Icc u (u + L / d) := by
      intro v hv
      have huv : u ≤ v := S.min'_le v hv
      have hdif : d * (v - u) ≤ L := by
        have hs := hstep u hu v hv huv
        have h₁ := hvalues u hu
        have h₂ := hvalues v hv
        omega
      have hquot : v - u ≤ L / d := (Nat.le_div_iff_mul_le hd).mpr (by simpa [mul_comm] using hdif)
      exact Finset.mem_Icc.mpr ⟨huv, by omega⟩
    have hc := Finset.card_le_card hsub
    simpa only [Nat.card_Icc, Nat.add_assoc, Nat.add_sub_cancel_left] using hc
  · simp only [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]
    exact Nat.zero_le _

def intervalDivisorHits (a L d : ℕ) : Finset ℕ :=
  (Finset.Icc a (a + L)).filter (fun n => d ∣ n)

theorem intervalDivisorHits_card_le (a L : ℕ) {d : ℕ} (hd : 0 < d) :
    (intervalDivisorHits a L d).card ≤ L / d + 1 := by
  let S := (intervalDivisorHits a L d).image (fun n => n / d)
  have he : S.card = (intervalDivisorHits a L d).card := by
    apply Finset.card_image_iff.mpr
    intro n hn k hk he
    have hn' := (Finset.mem_filter.mp hn).2
    have hk' := (Finset.mem_filter.mp hk).2
    have h₁ := Nat.div_mul_cancel hn'
    have h₂ := Nat.div_mul_cancel hk'
    change n / d = k / d at he
    exact h₁.symm.trans ((congrArg (fun t => t * d) he).trans h₂)
  rw [← he]
  apply interval_index_card_le S (fun q => d * q) a L d hd
  · intro q hq
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hq
    have hdn := (Finset.mem_filter.mp hn).2
    rw [Nat.mul_div_cancel' hdn]
    exact Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
  · intro u _ v _ huv
    exact le_of_eq (Nat.mul_sub_left_distrib d v u)

theorem intervalDivisorHits_card_le_real (a L : ℕ) {d : ℕ} (hd : 0 < d) :
    ((intervalDivisorHits a L d).card : ℝ) ≤ (L : ℝ) / d + 1 := by
  have hc : ((intervalDivisorHits a L d).card : ℝ) ≤ ((L / d : ℕ) : ℝ) + 1 := by
    exact_mod_cast intervalDivisorHits_card_le a L hd
  exact hc.trans (add_le_add_right (Nat.cast_div_le (α := ℝ) (m := L) (n := d)) 1)

/-- Positive square-root indices above Q have spacing at least m*Q. -/
theorem square_quotient_spacing (m Q u v : ℕ) (hQ : Q ≤ u) (huv : u ≤ v) :
    (m * Q) * (v - u) ≤ m * v ^ 2 - m * u ^ 2 := by
  have hdiff : v = u + (v - u) := by omega
  have hs : u ^ 2 + Q * (v - u) ≤ v ^ 2 := by
    have h := Nat.mul_le_mul_right (v - u) hQ
    nlinarith [sq_nonneg (v - u : ℤ)]
  have hmul := Nat.mul_le_mul_left m hs
  exact Nat.le_sub_of_add_le (by nlinarith [hmul])

def squareQuotientRoots (a L Q m : ℕ) : Finset ℕ :=
  (Finset.Icc (Q + 1) (a + L)).filter (fun q => a ≤ m * q ^ 2 ∧ m * q ^ 2 ≤ a + L)

theorem squareQuotientRoots_card_le (a L : ℕ) {Q m : ℕ} (hQ : 0 < Q) (hm : 0 < m) :
    (squareQuotientRoots a L Q m).card ≤ L / (m * Q) + 1 := by
  apply interval_index_card_le _ (fun q => m * q ^ 2) a L (m * Q) (Nat.mul_pos hm hQ)
  · intro q hq
    exact (Finset.mem_filter.mp hq).2
  · intro u hu v _ huv
    have huQ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1).1
    exact square_quotient_spacing m Q u v (by omega) huv

theorem squareQuotientRoots_card_le_real (a L : ℕ) {Q m : ℕ} (hQ : 0 < Q) (hm : 0 < m) :
    ((squareQuotientRoots a L Q m).card : ℝ) ≤ (L : ℝ) / ((m : ℝ) * Q) + 1 := by
  have hc : ((squareQuotientRoots a L Q m).card : ℝ) ≤ ((L / (m * Q) : ℕ) : ℝ) + 1 := by
    exact_mod_cast squareQuotientRoots_card_le a L hQ hm
  have hd := Nat.cast_div_le (α := ℝ) (m := L) (n := m * Q)
  push_cast at hd
  exact hc.trans (add_le_add_right hd 1)

end
end TwinJacobsthal
