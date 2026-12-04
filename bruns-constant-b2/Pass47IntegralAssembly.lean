import Pass46ListAssembly

namespace TwinBrunSieve.Certificate47
open Certificate43 Certificate44 Certificate45 Certificate46

/-- The same checked rows give the exact rational bound for the folded integral. -/
theorem folded_integral_le_of_checked_rows (rs : List Row) (hc : checkRows rs = true)
    (hkeys : rs.map Row.k = (List.range 9999).map (fun i : ℕ => (i : ℤ)+1))
    (hsum : (-100000000000000 : ℤ)+(rs.map Row.upperIntegral).sum = -2144522432660160657) :
    (∫ v in (0 : ℝ)..(1/2 : ℝ), vaalerFoldedIntegrand v) ≤
      (-2144522432660160657 : ℝ)/10^18 := by
  have hlen : rs.length = 9999 := by simpa using congrArg List.length hkeys
  have hcell (k : ℕ) (hk : k < 9999) :
      (∫ v in vaalerUniformPoint 9999 k..vaalerUniformPoint 9999 (k+1),
        vaalerFoldedIntegrand v) ≤ ((rowAt rs k).upperIntegral : ℝ)/10^18 := by
    have h := checkRows_sound hc (rowAt_mem (by omega : k < rs.length))
    rw [rowAt_index hkeys hk] at h
    have h' := meshCellCheck_integral_bound h
    have hl : vaalerUniformPoint 9999 k = ((k : ℝ)+1)/20000 := by
      norm_num [vaalerUniformPoint]
    have hr : vaalerUniformPoint 9999 (k+1) = (((k : ℝ)+1)+1)/20000 := by
      norm_num [vaalerUniformPoint]
    rw [hl,hr]
    simpa only [Int.cast_add,Int.cast_natCast,Int.cast_one,candidateScale,
      Int.cast_pow,Int.cast_ofNat] using h'
  have hsum' : (-100000000000000 : ℤ)+
      ∑ k ∈ Finset.range 9999,(rowAt rs k).upperIntegral = -2144522432660160657 := by
    rw [← hlen,sum_rowAt_upper]
    exact hsum
  rw [vaalerFoldedIntegral_partition (fun _ hk => vaalerUniformPoint_mem hk)
    (fun k _ => vaalerUniformPoint_mono 9999 (Nat.le_succ k)) (vaalerUniformPoint_last 9999)]
  have h0 := (vaalerInitialCell_integral_bounds
    (vaalerUniformPoint_mem (Nat.zero_le 9999)).1.le
    (vaalerUniformPoint_first_le_quarter (by norm_num : 1 ≤ 9999))).2
  rw [Certificate40.stored_initial_cell] at h0
  have hbound := add_le_add h0
    (Finset.sum_le_sum (s := Finset.range 9999) (fun k hk => hcell k (Finset.mem_range.mp hk)))
  rw [Certificate40.scaled_sum,← add_div,← Int.cast_add,hsum'] at hbound
  simpa only [Int.cast_neg,Int.cast_ofNat] using hbound

/-- A sharper rational energy comparison using the exact checked integral total. -/
theorem energy_le_0898763_of_integral
    (hu : (∫ v in (0 : ℝ)..(1/2 : ℝ), vaalerFoldedIntegrand v) ≤
      (-2144522432660160657 : ℝ)/10^18) :
    vaalerEnergyConstant ≤ (898763/1000000 : ℝ) := by
  apply vaalerEnergyConstant_le_of_integral_bound hu
  have hs : Real.pi^2 ≤ (3.14159265358979323847 : ℝ)^2 := by
    have h := mul_nonneg (sub_nonneg.mpr Real.pi_lt_d20.le)
      (show (0 : ℝ) ≤ 3.14159265358979323847+Real.pi by positivity)
    nlinarith [h]
  have hd : 0 < Real.pi^2 := sq_pos_of_pos Real.pi_pos
  have h : (2*((-2144522432660160657 : ℝ)/10^18))/Real.pi^2 ≤ 898763/1000000-4/3 := by
    apply (div_le_iff₀ hd).mpr
    nlinarith [hs]
  rw [div_mul_eq_mul_div]
  linarith

end TwinBrunSieve.Certificate47
