import BrunTitchmarsh.SupportQuotient
import BrunTitchmarsh.RealLevelSieve

/-! The displayed real-cutoff Selberg weights and their exact DIT identity. -/
namespace BrunTitchmarsh
open Finset

theorem selbergWeight_zero_off_support {D : Finset ℕ} (hD : DivisorClosed D)
    (hpos : ∀ n ∈ D, n ≠ 0) {d : ℕ} (hd : d ∉ D) : selbergWeight D d = 0 := by
  have hs : (∑ n ∈ D, if d ∣ n then (1 : ℝ)/n.totient else 0) = 0 := by
    apply sum_eq_zero
    intro n hn
    have hnot : ¬d ∣ n := fun h => hd (hD n hn (Nat.mem_divisors.mpr ⟨h,hpos n hn⟩))
    simp [hnot]
  rw [selbergWeight, hs, mul_zero]

noncomputable def factorizedSelbergWeight (M : ℕ) (W : ℝ) (d : ℕ) : ℝ := by
  classical
  exact if d ∈ sieveSupport M ⌊W⌋₊ then
    (ArithmeticFunction.moebius d : ℝ)*d / ((d.totient : ℝ)*jSum M W) *
      jSum (d*M) (W/d) else 0

theorem factorizedSelbergWeight_on_support {M d : ℕ} {W : ℝ}
    (hd : d ∈ sieveSupport M ⌊W⌋₊) :
    factorizedSelbergWeight M W d = (ArithmeticFunction.moebius d : ℝ)*d /
      ((d.totient : ℝ)*jSum M W) * jSum (d*M) (W/d) := by
  classical
  simp only [factorizedSelbergWeight, if_pos hd]

theorem factorizedSelbergWeight_off_support {M d : ℕ} {W : ℝ}
    (hd : d ∉ sieveSupport M ⌊W⌋₊) : factorizedSelbergWeight M W d = 0 := by
  classical
  simp only [factorizedSelbergWeight, if_neg hd]

theorem factorizedSelbergWeight_eq_selbergWeight (M : ℕ) (W : ℝ) (d : ℕ) :
    factorizedSelbergWeight M W d = selbergWeight (sieveSupport M ⌊W⌋₊) d := by
  classical
  by_cases hd : d ∈ sieveSupport M ⌊W⌋₊
  · rw [factorizedSelbergWeight_on_support hd, selbergWeight_factorized_nat hd]
    simp only [jSum, Nat.floor_div_natCast]
  · rw [factorizedSelbergWeight_off_support hd,
      selbergWeight_zero_off_support (sieveSupport_divisorClosed M _) (fun _ hn => sieveSupport_nonzero hn) hd]

theorem factorizedSelbergWeight_apply {M d : ℕ} {W : ℝ} (hdW : (d : ℝ) ≤ W)
    (hdM : d.Coprime M) :
    factorizedSelbergWeight M W d = (ArithmeticFunction.moebius d : ℝ)*d /
      ((d.totient : ℝ)*jSum M W) * jSum (d*M) (W/d) := by
  by_cases hsq : Squarefree d
  · exact factorizedSelbergWeight_on_support (mem_sieveSupport.mpr ⟨Nat.le_floor hdW,hsq,hdM⟩)
  · have hd : d ∉ sieveSupport M ⌊W⌋₊ := fun h => hsq (mem_sieveSupport.mp h).2.1
    simp [factorizedSelbergWeight_off_support hd, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]

theorem jSum_eq_moebius_coprime_sum (M : ℕ) (W : ℝ) :
    jSum M W = ∑ r ∈ (Icc 1 ⌊W⌋₊).filter (fun r => r.Coprime M),
      (ArithmeticFunction.moebius r : ℝ)^2/(r.totient : ℝ) := by
  classical
  unfold jSum selbergJ
  apply sum_subset
  · intro r hr
    obtain ⟨hrW,hrsq,hrM⟩ := mem_sieveSupport.mp hr
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hrsq.ne_zero,hrW⟩,hrM⟩
  · intro r hr hnot
    obtain ⟨hr,hrM⟩ := mem_filter.mp hr
    have hs : ¬Squarefree r := fun h => hnot (mem_sieveSupport.mpr ⟨(mem_Icc.mp hr).2,h,hrM⟩)
    simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]

theorem factorizedSelbergWeight_displayed {M d : ℕ} {W : ℝ} (hdW : (d : ℝ) ≤ W)
    (hdM : d.Coprime M) :
    factorizedSelbergWeight M W d = (ArithmeticFunction.moebius d : ℝ)*d /
      ((d.totient : ℝ)*jSum M W) *
        ∑ r ∈ (Icc 1 ⌊W/(d : ℝ)⌋₊).filter (fun r => r.Coprime (d*M)),
          (ArithmeticFunction.moebius r : ℝ)^2/(r.totient : ℝ) := by
  rw [factorizedSelbergWeight_apply hdW hdM, jSum_eq_moebius_coprime_sum (d*M)]

theorem factorizedSelbergWeight_one (M : ℕ) {W : ℝ} (hW : 1 ≤ W) :
    factorizedSelbergWeight M W 1 = 1 := by
  rw [factorizedSelbergWeight_eq_selbergWeight]
  exact selbergWeight_one (sieveSupport_one ((Nat.one_le_floor_iff _).mpr hW))
    (fun _ hn => (mem_sieveSupport.mp hn).2.1)

theorem factorizedSelbergWeight_energy (M : ℕ) {W : ℝ} (hW : 1 ≤ W) :
    selbergEnergy (sieveSupport M ⌊W⌋₊) (factorizedSelbergWeight M W) = 1/jSum M W := by
  have he : factorizedSelbergWeight M W = selbergWeight (sieveSupport M ⌊W⌋₊) :=
    funext (factorizedSelbergWeight_eq_selbergWeight M W)
  rw [he]
  exact selbergWeight_energy (sieveSupport_divisorClosed M _)
    (sieveSupport_one ((Nat.one_le_floor_iff _).mpr hW)) (fun _ hn => (mem_sieveSupport.mp hn).2.1)

theorem factorizedSelbergWeight_L1_support (M : ℕ) {W : ℝ} (hW : 1 ≤ W) :
    weightL1 (sieveSupport M ⌊W⌋₊) (factorizedSelbergWeight M W) = upsilonSum M W/jSum M W := by
  have he : factorizedSelbergWeight M W = selbergWeight (sieveSupport M ⌊W⌋₊) :=
    funext (factorizedSelbergWeight_eq_selbergWeight M W)
  rw [he]
  exact selbergWeight_L1 (sieveSupport_divisorClosed M _)
    (sieveSupport_one ((Nat.one_le_floor_iff _).mpr hW)) (fun _ hn => (mem_sieveSupport.mp hn).2.1)

theorem factorizedSelbergWeight_L1_full (M : ℕ) {W : ℝ} (hW : 1 ≤ W) :
    (∑ d ∈ (Icc 1 ⌊W⌋₊).filter (fun d => d.Coprime M), |factorizedSelbergWeight M W d|) =
      upsilonSum M W/jSum M W := by
  rw [← factorizedSelbergWeight_L1_support M hW]
  symm
  apply sum_subset
  · intro d hd
    obtain ⟨hdW,hdsq,hdM⟩ := mem_sieveSupport.mp hd
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hdsq.ne_zero,hdW⟩,hdM⟩
  · intro d _ hd
    rw [factorizedSelbergWeight_off_support hd, abs_zero]

end BrunTitchmarsh
