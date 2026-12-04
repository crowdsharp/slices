import Subcubic.Wheel210Certificates

namespace Subcubic.Wheel210

theorem absorbed_error_constant :
    (35*106/64 : ℝ)*(9/100)*(25/162) = 1855/2304 ∧
      (1855/2304 : ℝ)<81/100 := by norm_num

/-- Exact conversion to the scaled denominator. Both the wheel density in
the main term and the squared normalized weight sum are retained. -/
theorem scaled_selberg_identity (L U J : ℝ) :
    (8/35)*L/J+(106/35)*(U/J)^2 =
      L/((35/8)*J)+(35*106/64)*(U/((35/8)*J))^2 := by ring

theorem selberg_error_absorption {L J c : ℝ}
    (hL : 0<L) (hc : 0<c) (hJ : c<J) :
    L/J*(1+c/J) < L/(J-c) := by
  have hJ0 : 0<J := hc.trans hJ
  have hden : 0<J-c := sub_pos.mpr hJ
  apply (lt_div_iff₀ hden).mpr
  have he : L/J*(1+c/J)*(J-c)=L-L*c^2/J^2 := by
    field_simp
    ring
  rw [he]
  have hp : 0<L*c^2/J^2 := by positivity
  linarith

theorem scaled_selberg_bound {S L W U J : ℝ}
    (hL : 0<L) (hW : 0≤W) (hU : 0≤U) (hJ : 81/100 < (35/8)*J)
    (hUmax : U≤(3/10)*W) (hWsq : W^2=(25/162)*L)
    (hS : S≤(8/35)*L/J+(106/35)*(U/J)^2) :
    S < L/((35/8)*J-81/100) := by
  let K : ℝ := (35/8)*J
  have hK : 0<K := by dsimp [K]; linarith
  have hsq : U^2≤(9/100)*W^2 := by nlinarith
  have herr : (35*106/64)*U^2≤(81/100)*L := by
    rw [hWsq] at hsq
    nlinarith
  have hmain : (8/35)*L/J+(106/35)*(U/J)^2 ≤ L/K*(1+(81/100)/K) := by
    rw [scaled_selberg_identity]
    change L/K+(35*106/64)*(U/K)^2 ≤ L/K*(1+(81/100)/K)
    have hdiv := (div_le_div_iff_of_pos_right (sq_pos_of_pos hK)).mpr herr
    convert add_le_add_left hdiv (L/K) using 1 <;> ring
  exact (hS.trans hmain).trans_lt
    (selberg_error_absorption hL (by norm_num : (0 : ℝ)<81/100) hJ)

end Subcubic.Wheel210
