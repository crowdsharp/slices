import ChristofidesTspMatchingDag.Specs

namespace ChristofidesTspMatchingDag.EvenCycleTwoDisjointMatchingsWitness

theorem even_cycle_two_match_ok : Specs.EvenCycleTwoDisjointMatchingsWitnessSpec := by
  intro k cyc hpos eL₀ eR₀ eL₁ eR₁
  let M := 2 * (k + 1)
  have hEven (r : Fin (k + 1)) : (2 * r.val) % M = 2 * r.val :=
    Nat.mod_eq_of_lt (by have := r.isLt; dsimp [M]; omega)
  have hOdd (r : Fin (k + 1)) : (2 * r.val + 1) % M = 2 * r.val + 1 :=
    Nat.mod_eq_of_lt (by have := r.isLt; dsimp [M]; omega)
  have hNext (r : Fin (k + 1)) :
      (2 * r.val + 2) % M = if r.val = k then 0 else 2 * r.val + 2 := by
    split
    · rename_i hr
      simp [M, hr, Nat.mul_add]
    · apply Nat.mod_eq_of_lt
      have := r.isLt
      dsimp [M]
      omega
  have cmpEvenOdd (r s : Fin (k + 1)) : eL₀ r ≠ eR₀ s := by
    intro he
    have he := congrArg Fin.val (cyc.injective he)
    change (2 * r.val) % M = (2 * s.val + 1) % M at he
    rw [hEven, hOdd] at he
    omega
  have cmpOddNext (r s : Fin (k + 1)) : eL₁ r ≠ eR₁ s := by
    intro he
    have he := congrArg Fin.val (cyc.injective he)
    change (2 * r.val + 1) % M = (2 * s.val + 2) % M at he
    rw [hOdd, hNext] at he
    split at he <;> omega
  have injEven : Function.Injective eL₀ := by
    intro r s he
    have he := congrArg Fin.val (cyc.injective he)
    change (2 * r.val) % M = (2 * s.val) % M at he
    rw [hEven, hEven] at he
    exact Fin.ext (by omega)
  have injOdd : Function.Injective eR₀ := by
    intro r s he
    have he := congrArg Fin.val (cyc.injective he)
    change (2 * r.val + 1) % M = (2 * s.val + 1) % M at he
    rw [hOdd, hOdd] at he
    exact Fin.ext (by omega)
  have injNext : Function.Injective eR₁ := by
    intro r s he
    have he := congrArg Fin.val (cyc.injective he)
    change (2 * r.val + 2) % M = (2 * s.val + 2) % M at he
    rw [hNext, hNext] at he
    apply Fin.ext
    split at he <;> split at he <;> omega
  exact ⟨⟨fun r => cmpEvenOdd r r,
      fun r s h => ⟨fun he => h (injEven he), cmpEvenOdd r s, fun he => h (injOdd he)⟩⟩,
    ⟨fun r => cmpOddNext r r,
      fun r s h => ⟨fun he => h (injOdd he), cmpOddNext r s, fun he => h (injNext he)⟩⟩⟩

#print axioms even_cycle_two_match_ok
end ChristofidesTspMatchingDag.EvenCycleTwoDisjointMatchingsWitness
