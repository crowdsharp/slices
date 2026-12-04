import Pass90RegularPeak
import Pass90MixedSieve

namespace TwinBrunSieve.Certificate90Fourier
open MeasureTheory Set
open scoped BigOperators

noncomputable def centers (x y Q : ℝ) := (largeTwinPrimeInterval x y Q).image twinPrimeCenter

private theorem center_value {x y Q : ℝ} (hQ : 3≤Q) {p : ℕ} (hp : p∈largeTwinPrimeInterval x y Q) :
    6*(twinPrimeCenter p:ℝ)=(p:ℝ)+1 := by
  obtain ⟨hm,hu⟩ := mem_largeTwinPrimeInterval.mp hp
  obtain ⟨h1,h2,_,_⟩ := mem_twinPrimeInterval.mp hm
  have h := (twinPrimeCenter_equations h1 h2 (by exact_mod_cast hQ.trans_lt hu)).1
  exact_mod_cast (show 6*twinPrimeCenter p=(p:ℤ)+1 by omega)

theorem center_phase_identity {x y Q : ℝ} (hy : y≠0) (hQ : 3≤Q) (v : ℝ) :
    sieveFourierPolynomial (centers x y Q) (fun _ => 1) (v:AddCircle (1:ℝ)) =
      regularPhase (2*Real.pi*v/6) (x+1) *
        ∑ p ∈ largeTwinPrimeInterval x y Q, regularPhase (2*Real.pi*v*y/6) ((p-x)/y) := by
  rw [sieveFourierPolynomial_real,centers,Finset.sum_image,Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro p hp
    rw [one_mul,regularPhase,regularPhase,← Complex.exp_add]
    congr 1
    have h : (6:ℂ)*(twinPrimeCenter p:ℂ)=(p:ℂ)+1 := by exact_mod_cast center_value hQ hp
    have hy' : (y:ℂ)≠0 := by exact_mod_cast hy
    push_cast
    field_simp [hy']
    linear_combination (Real.pi:ℂ)*Complex.I*v*y*12*h
  · intro p hp q hq he
    have h1 := center_value hQ hp
    have h2 := center_value hQ hq
    rw [he] at h1
    exact_mod_cast (show (p:ℝ)=(q:ℝ) by linarith)

theorem removed_card_le {x y Q : ℝ} :
    ((twinPrimeInterval x y) \ (largeTwinPrimeInterval x y Q)).card ≤ ⌊Q⌋₊+1 := by
  apply le_trans (Finset.card_le_card (t:=Finset.range (⌊Q⌋₊+1)) _) (by rw [Finset.card_range])
  intro p hp
  obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp hp
  have hl : (p:ℝ) ≤ Q := le_of_not_gt fun h => hn (mem_largeTwinPrimeInterval.mpr ⟨hm,h⟩)
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hl))

theorem sifted_peak_lower {x y Q : ℝ} (hy : 0<y) (hQ : 3≤Q) (hs : (twinPrimeInterval x y).Nonempty)
    (v : ℝ) :
    let Z := ((twinPrimeInterval x y).card:ℝ)
    let ω := 2*Real.pi*v*y/6
    Z * (‖uniformPeak ω‖-|ω| * twinDiscrepancy x y) - (⌊Q⌋₊+1:ℕ) ≤
      ‖sieveFourierPolynomial (centers x y Q) (fun _ => 1) (v:AddCircle (1:ℝ))‖ := by
  classical
  intro Z ω
  let f := fun p : ℕ => regularPhase ω ((p-x)/y)
  let S := twinPrimeInterval x y
  let T := largeTwinPrimeInterval x y Q
  have sub : T⊆S := fun p hp => (mem_largeTwinPrimeInterval.mp hp).1
  have hz : 0<Z := by dsimp [Z]; exact_mod_cast Finset.card_pos.mpr hs
  have h := (norm_sub_norm_le (uniformPeak ω) (intervalPeak x y ω)).trans
    ((norm_sub_rev _ _).le.trans (actual_peak_error hy hs ω))
  have hnorm : ‖intervalPeak x y ω‖=(Z:ℝ)⁻¹*‖∑ p ∈ S, f p‖ := by
    change ‖(Z:ℝ)⁻¹ • ∑ p ∈ S, f p‖=_
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hz)]
  rw [hnorm] at h
  have h' := mul_le_mul_of_nonneg_left h hz.le
  rw [mul_sub,← mul_assoc,mul_inv_cancel₀ hz.ne',one_mul] at h'
  have hsum := norm_add_le (∑ p ∈ S \ T, f p) (∑ p ∈ T, f p)
  rw [Finset.sum_sdiff sub] at hsum
  have hab := norm_sum_le (S \ T) f
  simp only [f,phase_norm,Finset.sum_const, nsmul_eq_mul,mul_one] at hab
  have hcard : ((S \ T).card:ℝ) ≤ (⌊Q⌋₊+1:ℕ) := by exact_mod_cast removed_card_le (x:=x) (y:=y) (Q:=Q)
  rw [center_phase_identity hy.ne' hQ,norm_mul,phase_norm,one_mul]
  change _ ≤ ‖∑ p ∈ T, f p‖
  linarith only [h',hsum,hab,hcard]

end TwinBrunSieve.Certificate90Fourier
