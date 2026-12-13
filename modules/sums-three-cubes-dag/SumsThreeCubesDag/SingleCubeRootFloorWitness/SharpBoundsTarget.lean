import SumsThreeCubesDag.Specs

namespace SumsThreeCubesDag.SingleCubeRootFloorWitness

theorem single_cube_root_floor_ok : Specs.SingleCubeRootFloorWitnessSpec := by
  classical
  intro m hm
  let A := Finset.Icc 1 m
  let cubes := A.image (fun x : ℕ => x^3)
  have inj : Function.Injective (fun x : ℕ => x^3) := by
    intro a b h
    rcases lt_trichotomy a b with h₁ | h₁ | h₁
    · exact (Nat.pow_lt_pow_left h₁ (by decide : 3 ≠ 0)).ne h |>.elim
    · exact h₁
    · exact (Nat.pow_lt_pow_left h₁ (by decide : 3 ≠ 0)).ne h.symm |>.elim
  have hc : cubes.card = m := by simp [cubes,A,Finset.card_image_of_injective _ inj,Nat.card_Icc]
  calc
    m = cubes.card := hc.symm
    _ ≤ Specs.threeCubesCount (m^3) := by
      unfold Specs.threeCubesCount
      apply Finset.card_le_card
      intro n hn
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨hx₁,hxm⟩ := Finset.mem_Icc.mp hx
      have hpow : x^3 ≤ m^3 := Nat.pow_le_pow_left hxm _
      have hxM : x ≤ m^3 := hxm.trans (by
        calc
          m = m^1 := by simp
          _ ≤ m^3 := Nat.pow_le_pow_right hm (by decide))
      refine (@Finset.mem_filter ℕ _ (fun _ => Classical.propDecidable _) _ _).mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.one_le_pow 3 x hx₁,hpow⟩,x,
          Finset.mem_Icc.mpr ⟨Nat.zero_le _,hxM⟩,0,by simp,0,by simp,by simp⟩

#print axioms single_cube_root_floor_ok
end SumsThreeCubesDag.SingleCubeRootFloorWitness
