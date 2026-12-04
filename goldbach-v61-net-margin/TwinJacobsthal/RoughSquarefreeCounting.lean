import TwinJacobsthal.LargeSquareDivisors

open Filter Topology Asymptotics

namespace TwinJacobsthal
noncomputable section

/-- Every prime divisor of n is strictly larger than the natural cutoff z. -/
def RoughAbove (z n : ℕ) : Prop := ∀ p : ℕ, Nat.Prime p → p ∣ n → z < p

theorem rough_nonSquarefree_square_witness {z n : ℕ} (hn : ¬ Squarefree n)
    (hr : RoughAbove z n) : ∃ p, Nat.Prime p ∧ z < p ∧ p ^ 2 ∣ n := by
  rw [Nat.squarefree_iff_prime_squarefree] at hn
  push_neg at hn
  obtain ⟨p, hp, hd⟩ := hn
  have hpn : p ∣ n := dvd_trans (dvd_mul_right p p) hd
  exact ⟨p, hp, hr p hp hpn, by simpa [pow_two] using hd⟩

theorem rough_nonSquarefree_mem_split {a L z Q n : ℕ} (ha : 0 < a)
    (hnI : a ≤ n ∧ n ≤ a + L) (hr : RoughAbove z n) (hn : ¬ Squarefree n) :
    n ∈ smallSquareHits a L z Q ∪ largeSquareHits a L Q := by
  obtain ⟨p, hp, hzp, hd⟩ := rough_nonSquarefree_square_witness hn hr
  have hpn : p ∣ n := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hd
  have hpX : p ≤ a + L := (Nat.le_of_dvd (by omega) hpn).trans hnI.2
  by_cases hpQ : p ≤ Q
  · exact Finset.mem_union_left _ ((mem_smallSquareHits a L z Q n).mpr
      ⟨hnI.1, hnI.2, p, hzp, hpQ, hd⟩)
  · exact Finset.mem_union_right _ ((mem_smallSquareHits a L Q (a + L) n).mpr
      ⟨hnI.1, hnI.2, p, by omega, hpX, hd⟩)

def squareDiscardBudget (a L z Q : ℕ) : ℝ :=
  (L : ℝ) / z + Q + ((L : ℝ) / Q) * squareQuotientHarmonic ((a + L) / Q ^ 2) +
    ((a + L) / Q ^ 2 : ℕ)

theorem rough_nonSquarefree_count_le (S : Finset ℕ) {a z Q : ℕ}
    (ha : 0 < a) (hz : 0 < z) (hQ : 0 < Q) (L : ℕ)
    (hI : ∀ n ∈ S, a ≤ n ∧ n ≤ a + L) (hr : ∀ n ∈ S, RoughAbove z n) :
    ((S.filter (fun n => ¬ Squarefree n)).card : ℝ) ≤ squareDiscardBudget a L z Q := by
  classical
  have hsub : S.filter (fun n => ¬ Squarefree n) ⊆
      smallSquareHits a L z Q ∪ largeSquareHits a L Q := by
    intro n hn
    have h := Finset.mem_filter.mp hn
    exact rough_nonSquarefree_mem_split ha (hI n h.1) (hr n h.1) h.2
  have hc : ((S.filter (fun n => ¬ Squarefree n)).card : ℝ) ≤
      ((smallSquareHits a L z Q).card : ℝ) + (largeSquareHits a L Q).card := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hs := smallSquareHits_card_le a L Q hz
  have hl := largeSquareHits_card_le ha hQ L
  unfold squareDiscardBudget
  linarith

/-- The budget is bounded without floors or a remaining finite harmonic sum. -/
theorem squareDiscardBudget_le_log {a L z Q X : ℕ} (hX : a + L ≤ X) :
    squareDiscardBudget a L z Q ≤
      (L : ℝ) / z + Q + ((L : ℝ) / Q) * (1 + Real.log ((X : ℝ) + 1)) +
        (X : ℝ) / (Q : ℝ) ^ 2 := by
  let M := (a + L) / Q ^ 2
  have hMX : M ≤ X := (Nat.div_le_self _ _).trans hX
  have hMXr : (M : ℝ) ≤ X := by exact_mod_cast hMX
  have hH : squareQuotientHarmonic M ≤ 1 + Real.log ((X : ℝ) + 1) :=
    (squareQuotientHarmonic_le_log M).trans
      (add_le_add_left (Real.log_le_log (by positivity) (by linarith)) 1)
  have hM : (M : ℝ) ≤ (X : ℝ) / (Q : ℝ) ^ 2 := by
    have hd := Nat.cast_div_le (α := ℝ) (m := a + L) (n := Q ^ 2)
    have hXr : (a : ℝ) + L ≤ X := by exact_mod_cast hX
    push_cast at hd
    exact hd.trans (div_le_div_of_nonneg_right hXr (by positivity))
  have hmul := mul_le_mul_of_nonneg_left hH (by positivity : (0 : ℝ) ≤ (L : ℝ) / Q)
  unfold squareDiscardBudget
  dsimp [M] at hmul hM
  linarith

theorem squarefreeBad_shift_card (S : Finset ℕ) (k : ℕ) :
    ((S.filter (fun n => ¬ Squarefree (n + k))).card) =
      (((S.image (fun n => n + k)).filter (fun n => ¬ Squarefree n)).card) := by
  classical
  have he : (S.filter (fun n => ¬ Squarefree (n + k))).image (fun n => n + k) =
      (S.image (fun n => n + k)).filter (fun n => ¬ Squarefree n) := by
    ext n
    simp only [Finset.mem_image, Finset.mem_filter]
    aesop
  rw [← he]
  symm
  exact Finset.card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)

theorem millsSquarefreeBad_card_le_sum (S : Finset ℕ) (h : ℕ) :
    (millsSquarefreeBad h S).card ≤
      (S.filter (fun n => ¬ Squarefree n)).card +
      (S.filter (fun n => ¬ Squarefree (n + 2 * h))).card := by
  classical
  have hsub : millsSquarefreeBad h S ⊆
      S.filter (fun n => ¬ Squarefree n) ∪ S.filter (fun n => ¬ Squarefree (n + 2 * h)) := by
    intro n hn
    simp only [millsSquarefreeBad, Finset.mem_filter] at hn
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- An unconditional finite arithmetic estimate for the actual discarded pairs,
under interval membership and the stated prime-roughness hypotheses. -/
theorem millsSquarefreeBad_card_le_budgets (S : Finset ℕ) (h L : ℕ) {a z Q : ℕ}
    (ha : 0 < a) (hz : 0 < z) (hQ : 0 < Q)
    (hI : ∀ n ∈ S, a ≤ n ∧ n ≤ a + L)
    (hr : ∀ n ∈ S, RoughAbove z n ∧ RoughAbove z (n + 2 * h)) :
    ((millsSquarefreeBad h S).card : ℝ) ≤
      squareDiscardBudget a L z Q + squareDiscardBudget (a + 2 * h) L z Q := by
  classical
  have hfirst := rough_nonSquarefree_count_le S ha hz hQ L hI (fun n hn => (hr n hn).1)
  have hsecond := rough_nonSquarefree_count_le (S.image (fun n => n + 2 * h))
    (show 0 < a + 2 * h by omega) hz hQ L (by
      intro n hn
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
      have hi := hI m hm
      constructor <;> omega) (by
      intro n hn
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
      exact (hr m hm).2)
  rw [← squarefreeBad_shift_card S (2 * h)] at hsecond
  have hc : ((millsSquarefreeBad h S).card : ℝ) ≤
      ((S.filter (fun n => ¬ Squarefree n)).card : ℝ) +
      (S.filter (fun n => ¬ Squarefree (n + 2 * h))).card := by
    exact_mod_cast millsSquarefreeBad_card_le_sum S h
  linarith

/-- A clean four-term bound with a common upper endpoint X for both members. -/
theorem millsSquarefreeBad_card_le_log (S : Finset ℕ) (h L : ℕ) {a z Q X : ℕ}
    (ha : 0 < a) (hz : 0 < z) (hQ : 0 < Q) (hX : a + L + 2 * h ≤ X)
    (hI : ∀ n ∈ S, a ≤ n ∧ n ≤ a + L)
    (hr : ∀ n ∈ S, RoughAbove z n ∧ RoughAbove z (n + 2 * h)) :
    ((millsSquarefreeBad h S).card : ℝ) ≤
      2 * ((L : ℝ) / z + Q + ((L : ℝ) / Q) * (1 + Real.log ((X : ℝ) + 1)) +
        (X : ℝ) / (Q : ℝ) ^ 2) := by
  have hb := millsSquarefreeBad_card_le_budgets S h L ha hz hQ hI hr
  have h₁ := squareDiscardBudget_le_log (z := z) (Q := Q) (show a + L ≤ X by omega)
  have h₂ := squareDiscardBudget_le_log (z := z) (Q := Q) (show (a + 2 * h) + L ≤ X by omega)
  linarith

theorem mills_squarefree_card_partition (S : Finset ℕ) (h : ℕ) :
    ((S.filter (fun n => Squarefree n ∧ Squarefree (n + 2 * h))).card) +
      (millsSquarefreeBad h S).card = S.card := by
  classical
  simpa only [millsSquarefreeBad_inter, millsSquarefreeBad_complement] using
    Finset.card_sdiff_add_card_inter S (millsSquarefreeBad h S)

/-- A finite lower bound on the number of squarefree pairs, with no
asymptotic discarded-count premise. -/
theorem mills_squarefree_card_lower_budgets (S : Finset ℕ) (h L : ℕ) {a z Q : ℕ}
    (ha : 0 < a) (hz : 0 < z) (hQ : 0 < Q)
    (hI : ∀ n ∈ S, a ≤ n ∧ n ≤ a + L)
    (hr : ∀ n ∈ S, RoughAbove z n ∧ RoughAbove z (n + 2 * h)) :
    (S.card : ℝ) - (squareDiscardBudget a L z Q + squareDiscardBudget (a + 2 * h) L z Q) ≤
      ((S.filter (fun n => Squarefree n ∧ Squarefree (n + 2 * h))).card : ℝ) := by
  classical
  have hb := millsSquarefreeBad_card_le_budgets S h L ha hz hQ hI hr
  have hp : (((S.filter (fun n => Squarefree n ∧ Squarefree (n + 2 * h))).card : ℝ)) +
      (millsSquarefreeBad h S).card = S.card := by
    exact_mod_cast mills_squarefree_card_partition S h
  linarith

theorem mills_squarefree_exists_of_budgets (S : Finset ℕ) (h L : ℕ) {a z Q : ℕ}
    (ha : 0 < a) (hz : 0 < z) (hQ : 0 < Q)
    (hI : ∀ n ∈ S, a ≤ n ∧ n ≤ a + L)
    (hr : ∀ n ∈ S, RoughAbove z n ∧ RoughAbove z (n + 2 * h))
    (hb : squareDiscardBudget a L z Q + squareDiscardBudget (a + 2 * h) L z Q < (S.card : ℝ)) :
    ∃ n ∈ S, Squarefree n ∧ Squarefree (n + 2 * h) := by
  classical
  have hc := mills_squarefree_card_lower_budgets S h L ha hz hQ hI hr
  have hp : (0 : ℝ) < ((S.filter (fun n => Squarefree n ∧ Squarefree (n + 2 * h))).card : ℝ) := by
    linarith
  have hn : 0 < (S.filter (fun n => Squarefree n ∧ Squarefree (n + 2 * h))).card := by
    exact_mod_cast hp
  obtain ⟨n, hn⟩ := Finset.card_pos.mp hn
  exact ⟨n, (Finset.mem_filter.mp hn).1, (Finset.mem_filter.mp hn).2⟩

/-- The former actual-discard-count premise reduces to an explicit arithmetic
budget. Its asymptotic negligibility is the remaining analytic premise. -/
theorem mills_squarefree_count_from_interval_budgets
    (S : ℝ → Finset ℕ) (a L z Q : ℝ → ℕ) (h : ℕ) (b : ℝ) {c : ℝ} (hc : 0 < c)
    (hS : ∀ᶠ x : ℝ in atTop, c * powerLogScale b x ≤ ((S x).card : ℝ))
    (hdata : ∀ᶠ x : ℝ in atTop, 0 < a x ∧ 0 < z x ∧ 0 < Q x ∧
      (∀ n ∈ S x, a x ≤ n ∧ n ≤ a x + L x) ∧
      (∀ n ∈ S x, RoughAbove (z x) n ∧ RoughAbove (z x) (n + 2 * h)))
    (hbudget : (fun x : ℝ => squareDiscardBudget (a x) (L x) (z x) (Q x) +
      squareDiscardBudget (a x + 2 * h) (L x) (z x) (Q x)) =o[atTop] powerLogScale b) :
    ∀ᶠ x : ℝ in atTop, (c / 2) * powerLogScale b x ≤
      (((S x).filter (fun n => Squarefree n ∧ Squarefree (n + 2 * h))).card : ℝ) := by
  classical
  have hbad : (fun x : ℝ => ((millsSquarefreeBad h (S x)).card : ℝ)) =o[atTop] powerLogScale b := by
    apply IsLittleO.of_bound
    intro ε hε
    filter_upwards [hdata, hbudget.bound hε] with x hx hbound
    have hb := millsSquarefreeBad_card_le_budgets (S x) h (L x) hx.1 hx.2.1 hx.2.2.1
      hx.2.2.2.1 hx.2.2.2.2
    simp only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (millsSquarefreeBad h (S x)).card : (0 : ℝ) ≤ (millsSquarefreeBad h (S x)).card)]
    simp only [Real.norm_eq_abs] at hbound
    exact hb.trans ((le_abs_self _).trans hbound)
  have hi : (fun x : ℝ => ((S x ∩ millsSquarefreeBad h (S x)).card : ℝ)) =o[atTop]
      powerLogScale b := by simpa only [millsSquarefreeBad_inter] using hbad
  have hr := eventually_card_sdiff_powerLog_lower S (fun x => millsSquarefreeBad h (S x)) b hc hS hi
  simpa only [millsSquarefreeBad_complement] using hr

end
end TwinJacobsthal
