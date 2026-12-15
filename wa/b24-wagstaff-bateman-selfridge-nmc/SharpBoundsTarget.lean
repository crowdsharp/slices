import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Primality.Lucas
import Mathlib.Tactic.NormNum.Prime

private def nmcForm (p : ℕ) : Prop :=
  ∃ k : ℕ, p = 2 ^ k + 1 ∨ p + 1 = 2 ^ k ∨ p = 4 ^ k + 3 ∨ p + 3 = 4 ^ k

private def nmcChecks (p : ℕ) : Prop :=
  ((nmcForm p ∧ Nat.Prime (2^p-1)) → Nat.Prime ((2^p+1)/3)) ∧
  ((nmcForm p ∧ Nat.Prime ((2^p+1)/3)) → Nat.Prime (2^p-1)) ∧
  ((Nat.Prime (2^p-1) ∧ Nat.Prime ((2^p+1)/3)) → nmcForm p)


private theorem checkedPrime43691 : Nat.Prime 43691 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 6)
    (factorization := [(2, 1), (5, 1), (17, 1), (257, 1)]) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num

private theorem checkedPrime174763 : Nat.Prime 174763 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 17)
    (factorization := [(2, 1), (3, 2), (7, 1), (19, 1), (73, 1)]) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num

private theorem checkedPrime715827883 : Nat.Prime 715827883 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 5)
    (factorization := [(2, 1), (3, 1), (7, 1), (11, 1), (31, 1), (151, 1), (331, 1)]) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num

private theorem checkedPrime768614336404564651 : Nat.Prime 768614336404564651 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 3)
    (factorization := [(2, 1), (3, 1), (5, 2), (7, 1), (11, 1), (13, 1), (31, 1), (41, 1), (61, 1), (151, 1), (331, 1), (1321, 1)]) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num

private theorem checkedPrime92737 : Nat.Prime 92737 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 5)
    (factorization := [(2, 6), (3, 2), (7, 1), (23, 1)]) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num

private theorem checkedPrime649657 : Nat.Prime 649657 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 5)
    (factorization := [(2, 3), (3, 2), (7, 1), (1289, 1)]) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num

private theorem checkedPrime699053 : Nat.Prime 699053 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 2)
    (factorization := [(2, 2), (174763, 1)]) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact by norm_num
  · exact checkedPrime174763

private theorem checkedPrime77158673929 : Nat.Prime 77158673929 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 11)
    (factorization := [(2, 3), (3, 3), (7, 1), (73, 1), (699053, 1)]) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact checkedPrime699053

private theorem checkedPrime56713727820156410577229101238628035243 : Nat.Prime 56713727820156410577229101238628035243 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 3)
    (factorization := [(2, 1), (3, 2), (7, 2), (19, 1), (43, 1), (73, 1), (127, 1), (337, 1), (5419, 1), (92737, 1), (649657, 1), (77158673929, 1)]) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact checkedPrime92737
  · exact checkedPrime649657
  · exact checkedPrime77158673929

private theorem nmcAt3 : nmcChecks 3 := by
  have hm : Nat.Prime (2^3-1) := lucas_lehmer_sufficiency 3 (by decide) (by norm_num)
  have hw : Nat.Prime ((2^3+1)/3) := by norm_num
  have hf : nmcForm 3 := ⟨1, (Or.inl) rfl⟩
  exact ⟨fun _ => hw, fun _ => hm, fun _ => hf⟩

private theorem nmcAt5 : nmcChecks 5 := by
  have hm : Nat.Prime (2^5-1) := lucas_lehmer_sufficiency 5 (by decide) (by norm_num)
  have hw : Nat.Prime ((2^5+1)/3) := by norm_num
  have hf : nmcForm 5 := ⟨2, (Or.inl) rfl⟩
  exact ⟨fun _ => hw, fun _ => hm, fun _ => hf⟩

private theorem nmcAt7 : nmcChecks 7 := by
  have hm : Nat.Prime (2^7-1) := lucas_lehmer_sufficiency 7 (by decide) (by norm_num)
  have hw : Nat.Prime ((2^7+1)/3) := by norm_num
  have hf : nmcForm 7 := ⟨1, (Or.inr ∘ Or.inr ∘ Or.inl) rfl⟩
  exact ⟨fun _ => hw, fun _ => hm, fun _ => hf⟩

private theorem nmcAt11 : nmcChecks 11 := by
  have hm : ¬ Nat.Prime (2^11-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 11)
      (lucas_lehmer_necessity 11 (by decide) hp)
  have hf : ¬ nmcForm 11 := by
    rintro ⟨k,hk⟩
    have hklt : k < 4 := by
      by_contra! h
      have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) h
      have h4 := Nat.pow_le_pow_right (by decide : 0 < 4) h
      norm_num at h2 h4
      omega
    interval_cases k <;> norm_num at hk
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt13 : nmcChecks 13 := by
  have hm : Nat.Prime (2^13-1) := lucas_lehmer_sufficiency 13 (by decide) (by norm_num)
  have hw : Nat.Prime ((2^13+1)/3) := by norm_num
  have hf : nmcForm 13 := ⟨2, (Or.inr ∘ Or.inr ∘ Or.inr) rfl⟩
  exact ⟨fun _ => hw, fun _ => hm, fun _ => hf⟩

private theorem nmcAt17 : nmcChecks 17 := by
  have hm : Nat.Prime (2^17-1) := lucas_lehmer_sufficiency 17 (by decide) (by norm_num)
  have hw : Nat.Prime ((2^17+1)/3) := checkedPrime43691
  have hf : nmcForm 17 := ⟨4, (Or.inl) rfl⟩
  exact ⟨fun _ => hw, fun _ => hm, fun _ => hf⟩

private theorem nmcAt19 : nmcChecks 19 := by
  have hm : Nat.Prime (2^19-1) := lucas_lehmer_sufficiency 19 (by decide) (by norm_num)
  have hw : Nat.Prime ((2^19+1)/3) := checkedPrime174763
  have hf : nmcForm 19 := ⟨2, (Or.inr ∘ Or.inr ∘ Or.inl) rfl⟩
  exact ⟨fun _ => hw, fun _ => hm, fun _ => hf⟩

private theorem nmcAt23 : nmcChecks 23 := by
  have hm : ¬ Nat.Prime (2^23-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 23)
      (lucas_lehmer_necessity 23 (by decide) hp)
  have hf : ¬ nmcForm 23 := by
    rintro ⟨k,hk⟩
    have hklt : k < 5 := by
      by_contra! h
      have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) h
      have h4 := Nat.pow_le_pow_right (by decide : 0 < 4) h
      norm_num at h2 h4
      omega
    interval_cases k <;> norm_num at hk
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt29 : nmcChecks 29 := by
  have hm : ¬ Nat.Prime (2^29-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 29)
      (lucas_lehmer_necessity 29 (by decide) hp)
  have hw : ¬ Nat.Prime ((2^29+1)/3) :=
    Nat.not_prime_of_dvd_of_lt (m := 59) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨fun h => (hm h.2).elim, fun h => (hw h.2).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt31 : nmcChecks 31 := by
  have hm : Nat.Prime (2^31-1) := lucas_lehmer_sufficiency 31 (by decide) (by norm_num)
  have hw : Nat.Prime ((2^31+1)/3) := checkedPrime715827883
  have hf : nmcForm 31 := ⟨5, (Or.inr ∘ Or.inl) rfl⟩
  exact ⟨fun _ => hw, fun _ => hm, fun _ => hf⟩

private theorem nmcAt37 : nmcChecks 37 := by
  have hm : ¬ Nat.Prime (2^37-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 37)
      (lucas_lehmer_necessity 37 (by decide) hp)
  have hw : ¬ Nat.Prime ((2^37+1)/3) :=
    Nat.not_prime_of_dvd_of_lt (m := 1777) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨fun h => (hm h.2).elim, fun h => (hw h.2).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt41 : nmcChecks 41 := by
  have hm : ¬ Nat.Prime (2^41-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 41)
      (lucas_lehmer_necessity 41 (by decide) hp)
  have hw : ¬ Nat.Prime ((2^41+1)/3) :=
    Nat.not_prime_of_dvd_of_lt (m := 83) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨fun h => (hm h.2).elim, fun h => (hw h.2).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt43 : nmcChecks 43 := by
  have hm : ¬ Nat.Prime (2^43-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 43)
      (lucas_lehmer_necessity 43 (by decide) hp)
  have hf : ¬ nmcForm 43 := by
    rintro ⟨k,hk⟩
    have hklt : k < 6 := by
      by_contra! h
      have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) h
      have h4 := Nat.pow_le_pow_right (by decide : 0 < 4) h
      norm_num at h2 h4
      omega
    interval_cases k <;> norm_num at hk
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt47 : nmcChecks 47 := by
  have hm : ¬ Nat.Prime (2^47-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 47)
      (lucas_lehmer_necessity 47 (by decide) hp)
  have hw : ¬ Nat.Prime ((2^47+1)/3) :=
    Nat.not_prime_of_dvd_of_lt (m := 283) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨fun h => (hm h.2).elim, fun h => (hw h.2).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt53 : nmcChecks 53 := by
  have hm : ¬ Nat.Prime (2^53-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 53)
      (lucas_lehmer_necessity 53 (by decide) hp)
  have hw : ¬ Nat.Prime ((2^53+1)/3) :=
    Nat.not_prime_of_dvd_of_lt (m := 107) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨fun h => (hm h.2).elim, fun h => (hw h.2).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt59 : nmcChecks 59 := by
  have hm : ¬ Nat.Prime (2^59-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 59)
      (lucas_lehmer_necessity 59 (by decide) hp)
  have hw : ¬ Nat.Prime ((2^59+1)/3) :=
    Nat.not_prime_of_dvd_of_lt (m := 2833) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨fun h => (hm h.2).elim, fun h => (hw h.2).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt61 : nmcChecks 61 := by
  have hm : Nat.Prime (2^61-1) := lucas_lehmer_sufficiency 61 (by decide) (by norm_num)
  have hw : Nat.Prime ((2^61+1)/3) := checkedPrime768614336404564651
  have hf : nmcForm 61 := ⟨3, (Or.inr ∘ Or.inr ∘ Or.inr) rfl⟩
  exact ⟨fun _ => hw, fun _ => hm, fun _ => hf⟩

private theorem nmcAt73 : nmcChecks 73 := by
  have hm : ¬ Nat.Prime (2^73-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 73)
      (lucas_lehmer_necessity 73 (by decide) hp)
  have hw : ¬ Nat.Prime ((2^73+1)/3) :=
    Nat.not_prime_of_dvd_of_lt (m := 1753) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨fun h => (hm h.2).elim, fun h => (hw h.2).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt79 : nmcChecks 79 := by
  have hm : ¬ Nat.Prime (2^79-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 79)
      (lucas_lehmer_necessity 79 (by decide) hp)
  have hf : ¬ nmcForm 79 := by
    rintro ⟨k,hk⟩
    have hklt : k < 7 := by
      by_contra! h
      have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) h
      have h4 := Nat.pow_le_pow_right (by decide : 0 < 4) h
      norm_num at h2 h4
      omega
    interval_cases k <;> norm_num at hk
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt83 : nmcChecks 83 := by
  have hm : ¬ Nat.Prime (2^83-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 83)
      (lucas_lehmer_necessity 83 (by decide) hp)
  have hw : ¬ Nat.Prime ((2^83+1)/3) :=
    Nat.not_prime_of_dvd_of_lt (m := 499) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨fun h => (hm h.2).elim, fun h => (hw h.2).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt97 : nmcChecks 97 := by
  have hm : ¬ Nat.Prime (2^97-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 97)
      (lucas_lehmer_necessity 97 (by decide) hp)
  have hw : ¬ Nat.Prime ((2^97+1)/3) :=
    Nat.not_prime_of_dvd_of_lt (m := 971) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨fun h => (hm h.2).elim, fun h => (hw h.2).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt101 : nmcChecks 101 := by
  have hm : ¬ Nat.Prime (2^101-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 101)
      (lucas_lehmer_necessity 101 (by decide) hp)
  have hf : ¬ nmcForm 101 := by
    rintro ⟨k,hk⟩
    have hklt : k < 7 := by
      by_contra! h
      have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) h
      have h4 := Nat.pow_le_pow_right (by decide : 0 < 4) h
      norm_num at h2 h4
      omega
    interval_cases k <;> norm_num at hk
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt113 : nmcChecks 113 := by
  have hm : ¬ Nat.Prime (2^113-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 113)
      (lucas_lehmer_necessity 113 (by decide) hp)
  have hw : ¬ Nat.Prime ((2^113+1)/3) :=
    Nat.not_prime_of_dvd_of_lt (m := 227) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨fun h => (hm h.2).elim, fun h => (hw h.2).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt127 : nmcChecks 127 := by
  have hm : Nat.Prime (2^127-1) := lucas_lehmer_sufficiency 127 (by decide) (by norm_num)
  have hw : Nat.Prime ((2^127+1)/3) := checkedPrime56713727820156410577229101238628035243
  have hf : nmcForm 127 := ⟨7, (Or.inr ∘ Or.inl) rfl⟩
  exact ⟨fun _ => hw, fun _ => hm, fun _ => hf⟩

private theorem nmcAt131 : nmcChecks 131 := by
  have hm : ¬ Nat.Prime (2^131-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 131)
      (lucas_lehmer_necessity 131 (by decide) hp)
  have hw : ¬ Nat.Prime ((2^131+1)/3) :=
    Nat.not_prime_of_dvd_of_lt (m := 1049) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨fun h => (hm h.2).elim, fun h => (hw h.2).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt137 : nmcChecks 137 := by
  have hm : ¬ Nat.Prime (2^137-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 137)
      (lucas_lehmer_necessity 137 (by decide) hp)
  have hw : ¬ Nat.Prime ((2^137+1)/3) :=
    Nat.not_prime_of_dvd_of_lt (m := 1097) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨fun h => (hm h.2).elim, fun h => (hw h.2).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt149 : nmcChecks 149 := by
  have hm : ¬ Nat.Prime (2^149-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 149)
      (lucas_lehmer_necessity 149 (by decide) hp)
  have hw : ¬ Nat.Prime ((2^149+1)/3) :=
    Nat.not_prime_of_dvd_of_lt (m := 1193) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨fun h => (hm h.2).elim, fun h => (hw h.2).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt157 : nmcChecks 157 := by
  have hm : ¬ Nat.Prime (2^157-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 157)
      (lucas_lehmer_necessity 157 (by decide) hp)
  have hw : ¬ Nat.Prime ((2^157+1)/3) :=
    Nat.not_prime_of_dvd_of_lt (m := 15073) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨fun h => (hm h.2).elim, fun h => (hw h.2).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt167 : nmcChecks 167 := by
  have hm : ¬ Nat.Prime (2^167-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 167)
      (lucas_lehmer_necessity 167 (by decide) hp)
  have hf : ¬ nmcForm 167 := by
    rintro ⟨k,hk⟩
    have hklt : k < 8 := by
      by_contra! h
      have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) h
      have h4 := Nat.pow_le_pow_right (by decide : 0 < 4) h
      norm_num at h2 h4
      omega
    interval_cases k <;> norm_num at hk
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt173 : nmcChecks 173 := by
  have hm : ¬ Nat.Prime (2^173-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 173)
      (lucas_lehmer_necessity 173 (by decide) hp)
  have hw : ¬ Nat.Prime ((2^173+1)/3) :=
    Nat.not_prime_of_dvd_of_lt (m := 347) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨fun h => (hm h.2).elim, fun h => (hw h.2).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt181 : nmcChecks 181 := by
  have hm : ¬ Nat.Prime (2^181-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 181)
      (lucas_lehmer_necessity 181 (by decide) hp)
  have hw : ¬ Nat.Prime ((2^181+1)/3) :=
    Nat.not_prime_of_dvd_of_lt (m := 1811) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨fun h => (hm h.2).elim, fun h => (hw h.2).elim, fun h => (hm h.1).elim⟩

private theorem not_form_of_small {p : ℕ} (hp : p + 3 < 2^10)
    (h : ∀ k < 10, ¬(p = 2^k + 1 ∨ p + 1 = 2^k ∨ p = 4^k + 3 ∨ p + 3 = 4^k)) :
    ¬ nmcForm p := by
  rintro ⟨k, hk⟩
  by_cases hs : k < 10
  · exact h k hs hk
  · have h2 := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.le_of_not_gt hs)
    have h4 := Nat.pow_le_pow_right (by norm_num : 0 < 4) (Nat.le_of_not_gt hs)
    norm_num at h2 h4 hp
    omega
private theorem nmcAt191 : nmcChecks 191 := by
  have hm : ¬ Nat.Prime (2^191-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 191)
      (lucas_lehmer_necessity 191 (by norm_num) hp)
  have hf : ¬ nmcForm 191 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt193 : nmcChecks 193 := by
  have hm : ¬ Nat.Prime (2^193-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 193)
      (lucas_lehmer_necessity 193 (by norm_num) hp)
  have hf : ¬ nmcForm 193 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt197 : nmcChecks 197 := by
  have hm : ¬ Nat.Prime (2^197-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 197)
      (lucas_lehmer_necessity 197 (by norm_num) hp)
  have hf : ¬ nmcForm 197 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt199 : nmcChecks 199 := by
  have hm : ¬ Nat.Prime (2^199-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 199)
      (lucas_lehmer_necessity 199 (by norm_num) hp)
  have hf : ¬ nmcForm 199 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt211 : nmcChecks 211 := by
  have hm : ¬ Nat.Prime (2^211-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 211)
      (lucas_lehmer_necessity 211 (by norm_num) hp)
  have hf : ¬ nmcForm 211 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt223 : nmcChecks 223 := by
  have hm : ¬ Nat.Prime (2^223-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 223)
      (lucas_lehmer_necessity 223 (by norm_num) hp)
  have hf : ¬ nmcForm 223 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt227 : nmcChecks 227 := by
  have hm : ¬ Nat.Prime (2^227-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 227)
      (lucas_lehmer_necessity 227 (by norm_num) hp)
  have hf : ¬ nmcForm 227 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt229 : nmcChecks 229 := by
  have hm : ¬ Nat.Prime (2^229-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 229)
      (lucas_lehmer_necessity 229 (by norm_num) hp)
  have hf : ¬ nmcForm 229 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt233 : nmcChecks 233 := by
  have hm : ¬ Nat.Prime (2^233-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 233)
      (lucas_lehmer_necessity 233 (by norm_num) hp)
  have hf : ¬ nmcForm 233 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt239 : nmcChecks 239 := by
  have hm : ¬ Nat.Prime (2^239-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 239)
      (lucas_lehmer_necessity 239 (by norm_num) hp)
  have hf : ¬ nmcForm 239 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt241 : nmcChecks 241 := by
  have hm : ¬ Nat.Prime (2^241-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 241)
      (lucas_lehmer_necessity 241 (by norm_num) hp)
  have hf : ¬ nmcForm 241 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt251 : nmcChecks 251 := by
  have hm : ¬ Nat.Prime (2^251-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 251)
      (lucas_lehmer_necessity 251 (by norm_num) hp)
  have hf : ¬ nmcForm 251 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt263 : nmcChecks 263 := by
  have hm : ¬ Nat.Prime (2^263-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 263)
      (lucas_lehmer_necessity 263 (by norm_num) hp)
  have hf : ¬ nmcForm 263 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt269 : nmcChecks 269 := by
  have hm : ¬ Nat.Prime (2^269-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 269)
      (lucas_lehmer_necessity 269 (by norm_num) hp)
  have hf : ¬ nmcForm 269 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt271 : nmcChecks 271 := by
  have hm : ¬ Nat.Prime (2^271-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 271)
      (lucas_lehmer_necessity 271 (by norm_num) hp)
  have hf : ¬ nmcForm 271 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt277 : nmcChecks 277 := by
  have hm : ¬ Nat.Prime (2^277-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 277)
      (lucas_lehmer_necessity 277 (by norm_num) hp)
  have hf : ¬ nmcForm 277 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt281 : nmcChecks 281 := by
  have hm : ¬ Nat.Prime (2^281-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 281)
      (lucas_lehmer_necessity 281 (by norm_num) hp)
  have hf : ¬ nmcForm 281 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt283 : nmcChecks 283 := by
  have hm : ¬ Nat.Prime (2^283-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 283)
      (lucas_lehmer_necessity 283 (by norm_num) hp)
  have hf : ¬ nmcForm 283 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt293 : nmcChecks 293 := by
  have hm : ¬ Nat.Prime (2^293-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 293)
      (lucas_lehmer_necessity 293 (by norm_num) hp)
  have hf : ¬ nmcForm 293 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt307 : nmcChecks 307 := by
  have hm : ¬ Nat.Prime (2^307-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 307)
      (lucas_lehmer_necessity 307 (by norm_num) hp)
  have hf : ¬ nmcForm 307 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt311 : nmcChecks 311 := by
  have hm : ¬ Nat.Prime (2^311-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 311)
      (lucas_lehmer_necessity 311 (by norm_num) hp)
  have hf : ¬ nmcForm 311 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt313 : nmcChecks 313 := by
  have hm : ¬ Nat.Prime (2^313-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 313)
      (lucas_lehmer_necessity 313 (by norm_num) hp)
  have hf : ¬ nmcForm 313 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt317 : nmcChecks 317 := by
  have hm : ¬ Nat.Prime (2^317-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 317)
      (lucas_lehmer_necessity 317 (by norm_num) hp)
  have hf : ¬ nmcForm 317 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt331 : nmcChecks 331 := by
  have hm : ¬ Nat.Prime (2^331-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 331)
      (lucas_lehmer_necessity 331 (by norm_num) hp)
  have hf : ¬ nmcForm 331 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt337 : nmcChecks 337 := by
  have hm : ¬ Nat.Prime (2^337-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 337)
      (lucas_lehmer_necessity 337 (by norm_num) hp)
  have hf : ¬ nmcForm 337 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt347 : nmcChecks 347 := by
  have hm : ¬ Nat.Prime (2^347-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 347)
      (lucas_lehmer_necessity 347 (by norm_num) hp)
  have hf : ¬ nmcForm 347 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt349 : nmcChecks 349 := by
  have hm : ¬ Nat.Prime (2^349-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 349)
      (lucas_lehmer_necessity 349 (by norm_num) hp)
  have hf : ¬ nmcForm 349 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt353 : nmcChecks 353 := by
  have hm : ¬ Nat.Prime (2^353-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 353)
      (lucas_lehmer_necessity 353 (by norm_num) hp)
  have hf : ¬ nmcForm 353 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt359 : nmcChecks 359 := by
  have hm : ¬ Nat.Prime (2^359-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 359)
      (lucas_lehmer_necessity 359 (by norm_num) hp)
  have hf : ¬ nmcForm 359 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt367 : nmcChecks 367 := by
  have hm : ¬ Nat.Prime (2^367-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 367)
      (lucas_lehmer_necessity 367 (by norm_num) hp)
  have hf : ¬ nmcForm 367 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt373 : nmcChecks 373 := by
  have hm : ¬ Nat.Prime (2^373-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 373)
      (lucas_lehmer_necessity 373 (by norm_num) hp)
  have hf : ¬ nmcForm 373 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt379 : nmcChecks 379 := by
  have hm : ¬ Nat.Prime (2^379-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 379)
      (lucas_lehmer_necessity 379 (by norm_num) hp)
  have hf : ¬ nmcForm 379 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt383 : nmcChecks 383 := by
  have hm : ¬ Nat.Prime (2^383-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 383)
      (lucas_lehmer_necessity 383 (by norm_num) hp)
  have hf : ¬ nmcForm 383 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt389 : nmcChecks 389 := by
  have hm : ¬ Nat.Prime (2^389-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 389)
      (lucas_lehmer_necessity 389 (by norm_num) hp)
  have hf : ¬ nmcForm 389 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt397 : nmcChecks 397 := by
  have hm : ¬ Nat.Prime (2^397-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 397)
      (lucas_lehmer_necessity 397 (by norm_num) hp)
  have hf : ¬ nmcForm 397 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt401 : nmcChecks 401 := by
  have hm : ¬ Nat.Prime (2^401-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 401)
      (lucas_lehmer_necessity 401 (by norm_num) hp)
  have hf : ¬ nmcForm 401 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt409 : nmcChecks 409 := by
  have hm : ¬ Nat.Prime (2^409-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 409)
      (lucas_lehmer_necessity 409 (by norm_num) hp)
  have hf : ¬ nmcForm 409 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt419 : nmcChecks 419 := by
  have hm : ¬ Nat.Prime (2^419-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 419)
      (lucas_lehmer_necessity 419 (by norm_num) hp)
  have hf : ¬ nmcForm 419 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt421 : nmcChecks 421 := by
  have hm : ¬ Nat.Prime (2^421-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 421)
      (lucas_lehmer_necessity 421 (by norm_num) hp)
  have hf : ¬ nmcForm 421 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt431 : nmcChecks 431 := by
  have hm : ¬ Nat.Prime (2^431-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 431)
      (lucas_lehmer_necessity 431 (by norm_num) hp)
  have hf : ¬ nmcForm 431 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt433 : nmcChecks 433 := by
  have hm : ¬ Nat.Prime (2^433-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 433)
      (lucas_lehmer_necessity 433 (by norm_num) hp)
  have hf : ¬ nmcForm 433 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt439 : nmcChecks 439 := by
  have hm : ¬ Nat.Prime (2^439-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 439)
      (lucas_lehmer_necessity 439 (by norm_num) hp)
  have hf : ¬ nmcForm 439 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt443 : nmcChecks 443 := by
  have hm : ¬ Nat.Prime (2^443-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 443)
      (lucas_lehmer_necessity 443 (by norm_num) hp)
  have hf : ¬ nmcForm 443 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt449 : nmcChecks 449 := by
  have hm : ¬ Nat.Prime (2^449-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 449)
      (lucas_lehmer_necessity 449 (by norm_num) hp)
  have hf : ¬ nmcForm 449 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt457 : nmcChecks 457 := by
  have hm : ¬ Nat.Prime (2^457-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 457)
      (lucas_lehmer_necessity 457 (by norm_num) hp)
  have hf : ¬ nmcForm 457 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt461 : nmcChecks 461 := by
  have hm : ¬ Nat.Prime (2^461-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 461)
      (lucas_lehmer_necessity 461 (by norm_num) hp)
  have hf : ¬ nmcForm 461 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt463 : nmcChecks 463 := by
  have hm : ¬ Nat.Prime (2^463-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 463)
      (lucas_lehmer_necessity 463 (by norm_num) hp)
  have hf : ¬ nmcForm 463 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt467 : nmcChecks 467 := by
  have hm : ¬ Nat.Prime (2^467-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 467)
      (lucas_lehmer_necessity 467 (by norm_num) hp)
  have hf : ¬ nmcForm 467 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt479 : nmcChecks 479 := by
  have hm : ¬ Nat.Prime (2^479-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 479)
      (lucas_lehmer_necessity 479 (by norm_num) hp)
  have hf : ¬ nmcForm 479 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt487 : nmcChecks 487 := by
  have hm : ¬ Nat.Prime (2^487-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 487)
      (lucas_lehmer_necessity 487 (by norm_num) hp)
  have hf : ¬ nmcForm 487 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt491 : nmcChecks 491 := by
  have hm : ¬ Nat.Prime (2^491-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 491)
      (lucas_lehmer_necessity 491 (by norm_num) hp)
  have hf : ¬ nmcForm 491 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt499 : nmcChecks 499 := by
  have hm : ¬ Nat.Prime (2^499-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 499)
      (lucas_lehmer_necessity 499 (by norm_num) hp)
  have hf : ¬ nmcForm 499 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt503 : nmcChecks 503 := by
  have hm : ¬ Nat.Prime (2^503-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 503)
      (lucas_lehmer_necessity 503 (by norm_num) hp)
  have hf : ¬ nmcForm 503 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt509 : nmcChecks 509 := by
  have hm : ¬ Nat.Prime (2^509-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 509)
      (lucas_lehmer_necessity 509 (by norm_num) hp)
  have hf : ¬ nmcForm 509 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt523 : nmcChecks 523 := by
  have hm : ¬ Nat.Prime (2^523-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 523)
      (lucas_lehmer_necessity 523 (by norm_num) hp)
  have hf : ¬ nmcForm 523 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt541 : nmcChecks 541 := by
  have hm : ¬ Nat.Prime (2^541-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 541)
      (lucas_lehmer_necessity 541 (by norm_num) hp)
  have hf : ¬ nmcForm 541 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt547 : nmcChecks 547 := by
  have hm : ¬ Nat.Prime (2^547-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 547)
      (lucas_lehmer_necessity 547 (by norm_num) hp)
  have hf : ¬ nmcForm 547 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt557 : nmcChecks 557 := by
  have hm : ¬ Nat.Prime (2^557-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 557)
      (lucas_lehmer_necessity 557 (by norm_num) hp)
  have hf : ¬ nmcForm 557 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt563 : nmcChecks 563 := by
  have hm : ¬ Nat.Prime (2^563-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 563)
      (lucas_lehmer_necessity 563 (by norm_num) hp)
  have hf : ¬ nmcForm 563 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt569 : nmcChecks 569 := by
  have hm : ¬ Nat.Prime (2^569-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 569)
      (lucas_lehmer_necessity 569 (by norm_num) hp)
  have hf : ¬ nmcForm 569 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt571 : nmcChecks 571 := by
  have hm : ¬ Nat.Prime (2^571-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 571)
      (lucas_lehmer_necessity 571 (by norm_num) hp)
  have hf : ¬ nmcForm 571 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt577 : nmcChecks 577 := by
  have hm : ¬ Nat.Prime (2^577-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 577)
      (lucas_lehmer_necessity 577 (by norm_num) hp)
  have hf : ¬ nmcForm 577 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt587 : nmcChecks 587 := by
  have hm : ¬ Nat.Prime (2^587-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 587)
      (lucas_lehmer_necessity 587 (by norm_num) hp)
  have hf : ¬ nmcForm 587 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt593 : nmcChecks 593 := by
  have hm : ¬ Nat.Prime (2^593-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 593)
      (lucas_lehmer_necessity 593 (by norm_num) hp)
  have hf : ¬ nmcForm 593 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt599 : nmcChecks 599 := by
  have hm : ¬ Nat.Prime (2^599-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 599)
      (lucas_lehmer_necessity 599 (by norm_num) hp)
  have hf : ¬ nmcForm 599 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt601 : nmcChecks 601 := by
  have hm : ¬ Nat.Prime (2^601-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 601)
      (lucas_lehmer_necessity 601 (by norm_num) hp)
  have hf : ¬ nmcForm 601 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt613 : nmcChecks 613 := by
  have hm : ¬ Nat.Prime (2^613-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 613)
      (lucas_lehmer_necessity 613 (by norm_num) hp)
  have hf : ¬ nmcForm 613 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt617 : nmcChecks 617 := by
  have hm : ¬ Nat.Prime (2^617-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 617)
      (lucas_lehmer_necessity 617 (by norm_num) hp)
  have hf : ¬ nmcForm 617 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt619 : nmcChecks 619 := by
  have hm : ¬ Nat.Prime (2^619-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 619)
      (lucas_lehmer_necessity 619 (by norm_num) hp)
  have hf : ¬ nmcForm 619 := by
    apply not_form_of_small (by norm_num)
    intro k hk
    interval_cases k <;> norm_num
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩


namespace SharpBounds

/-- Airtight Mathlib-bound spec: at least `K` distinct odd primes `p` verify the New Mersenne
    Conjecture coincidence (`(2^p - 1).Prime`, `((2^p + 1)/3).Prime`, and `p = 2^k ± 1` or `4^k ± 3`;
    `K = 7` for `p ∈ {3, 5, 7, 13, 17, 19, 31}`). -/
def B24WagstaffBatemanSelfridgeNmcBound (K : ℝ) : Prop :=
  let form : ℕ → Prop := fun p =>
    ∃ k : ℕ, p = 2 ^ k + 1 ∨ p + 1 = 2 ^ k ∨ p = 4 ^ k + 3 ∨ p + 3 = 4 ^ k
  ∃ S : Finset ℕ, K ≤ (S.card : ℝ) ∧
    ∀ p ∈ S, p.Prime ∧ Odd p ∧
      ((form p ∧ (2 ^ p - 1).Prime) → ((2 ^ p + 1) / 3).Prime) ∧
      ((form p ∧ ((2 ^ p + 1) / 3).Prime) → (2 ^ p - 1).Prime) ∧
      (((2 ^ p - 1).Prime ∧ ((2 ^ p + 1) / 3).Prime) → form p)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 400000 in
theorem target_bound : B24WagstaffBatemanSelfridgeNmcBound (100 : ℝ) := by
  let S : Finset ℕ := {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 73, 79, 83, 97, 101, 113, 127, 131, 137, 149, 157, 167, 173, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 613, 617, 619}
  have hc : S.card = 100 := rfl
  refine ⟨S, by rw [hc]; norm_num, ?_⟩
  intro p hp
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by decide, nmcAt3⟩
  · exact ⟨by norm_num, by decide, nmcAt5⟩
  · exact ⟨by norm_num, by decide, nmcAt7⟩
  · exact ⟨by norm_num, by decide, nmcAt11⟩
  · exact ⟨by norm_num, by decide, nmcAt13⟩
  · exact ⟨by norm_num, by decide, nmcAt17⟩
  · exact ⟨by norm_num, by decide, nmcAt19⟩
  · exact ⟨by norm_num, by decide, nmcAt23⟩
  · exact ⟨by norm_num, by decide, nmcAt29⟩
  · exact ⟨by norm_num, by decide, nmcAt31⟩
  · exact ⟨by norm_num, by decide, nmcAt37⟩
  · exact ⟨by norm_num, by decide, nmcAt41⟩
  · exact ⟨by norm_num, by decide, nmcAt43⟩
  · exact ⟨by norm_num, by decide, nmcAt47⟩
  · exact ⟨by norm_num, by decide, nmcAt53⟩
  · exact ⟨by norm_num, by decide, nmcAt59⟩
  · exact ⟨by norm_num, by decide, nmcAt61⟩
  · exact ⟨by norm_num, by decide, nmcAt73⟩
  · exact ⟨by norm_num, by decide, nmcAt79⟩
  · exact ⟨by norm_num, by decide, nmcAt83⟩
  · exact ⟨by norm_num, by decide, nmcAt97⟩
  · exact ⟨by norm_num, by decide, nmcAt101⟩
  · exact ⟨by norm_num, by decide, nmcAt113⟩
  · exact ⟨by norm_num, by decide, nmcAt127⟩
  · exact ⟨by norm_num, by decide, nmcAt131⟩
  · exact ⟨by norm_num, by decide, nmcAt137⟩
  · exact ⟨by norm_num, by decide, nmcAt149⟩
  · exact ⟨by norm_num, by decide, nmcAt157⟩
  · exact ⟨by norm_num, by decide, nmcAt167⟩
  · exact ⟨by norm_num, by decide, nmcAt173⟩
  · exact ⟨by norm_num, by decide, nmcAt181⟩
  · exact ⟨by norm_num, by decide, nmcAt191⟩
  · exact ⟨by norm_num, by decide, nmcAt193⟩
  · exact ⟨by norm_num, by decide, nmcAt197⟩
  · exact ⟨by norm_num, by decide, nmcAt199⟩
  · exact ⟨by norm_num, by decide, nmcAt211⟩
  · exact ⟨by norm_num, by decide, nmcAt223⟩
  · exact ⟨by norm_num, by decide, nmcAt227⟩
  · exact ⟨by norm_num, by decide, nmcAt229⟩
  · exact ⟨by norm_num, by decide, nmcAt233⟩
  · exact ⟨by norm_num, by decide, nmcAt239⟩
  · exact ⟨by norm_num, by decide, nmcAt241⟩
  · exact ⟨by norm_num, by decide, nmcAt251⟩
  · exact ⟨by norm_num, by decide, nmcAt263⟩
  · exact ⟨by norm_num, by decide, nmcAt269⟩
  · exact ⟨by norm_num, by decide, nmcAt271⟩
  · exact ⟨by norm_num, by decide, nmcAt277⟩
  · exact ⟨by norm_num, by decide, nmcAt281⟩
  · exact ⟨by norm_num, by decide, nmcAt283⟩
  · exact ⟨by norm_num, by decide, nmcAt293⟩
  · exact ⟨by norm_num, by decide, nmcAt307⟩
  · exact ⟨by norm_num, by decide, nmcAt311⟩
  · exact ⟨by norm_num, by decide, nmcAt313⟩
  · exact ⟨by norm_num, by decide, nmcAt317⟩
  · exact ⟨by norm_num, by decide, nmcAt331⟩
  · exact ⟨by norm_num, by decide, nmcAt337⟩
  · exact ⟨by norm_num, by decide, nmcAt347⟩
  · exact ⟨by norm_num, by decide, nmcAt349⟩
  · exact ⟨by norm_num, by decide, nmcAt353⟩
  · exact ⟨by norm_num, by decide, nmcAt359⟩
  · exact ⟨by norm_num, by decide, nmcAt367⟩
  · exact ⟨by norm_num, by decide, nmcAt373⟩
  · exact ⟨by norm_num, by decide, nmcAt379⟩
  · exact ⟨by norm_num, by decide, nmcAt383⟩
  · exact ⟨by norm_num, by decide, nmcAt389⟩
  · exact ⟨by norm_num, by decide, nmcAt397⟩
  · exact ⟨by norm_num, by decide, nmcAt401⟩
  · exact ⟨by norm_num, by decide, nmcAt409⟩
  · exact ⟨by norm_num, by decide, nmcAt419⟩
  · exact ⟨by norm_num, by decide, nmcAt421⟩
  · exact ⟨by norm_num, by decide, nmcAt431⟩
  · exact ⟨by norm_num, by decide, nmcAt433⟩
  · exact ⟨by norm_num, by decide, nmcAt439⟩
  · exact ⟨by norm_num, by decide, nmcAt443⟩
  · exact ⟨by norm_num, by decide, nmcAt449⟩
  · exact ⟨by norm_num, by decide, nmcAt457⟩
  · exact ⟨by norm_num, by decide, nmcAt461⟩
  · exact ⟨by norm_num, by decide, nmcAt463⟩
  · exact ⟨by norm_num, by decide, nmcAt467⟩
  · exact ⟨by norm_num, by decide, nmcAt479⟩
  · exact ⟨by norm_num, by decide, nmcAt487⟩
  · exact ⟨by norm_num, by decide, nmcAt491⟩
  · exact ⟨by norm_num, by decide, nmcAt499⟩
  · exact ⟨by norm_num, by decide, nmcAt503⟩
  · exact ⟨by norm_num, by decide, nmcAt509⟩
  · exact ⟨by norm_num, by decide, nmcAt523⟩
  · exact ⟨by norm_num, by decide, nmcAt541⟩
  · exact ⟨by norm_num, by decide, nmcAt547⟩
  · exact ⟨by norm_num, by decide, nmcAt557⟩
  · exact ⟨by norm_num, by decide, nmcAt563⟩
  · exact ⟨by norm_num, by decide, nmcAt569⟩
  · exact ⟨by norm_num, by decide, nmcAt571⟩
  · exact ⟨by norm_num, by decide, nmcAt577⟩
  · exact ⟨by norm_num, by decide, nmcAt587⟩
  · exact ⟨by norm_num, by decide, nmcAt593⟩
  · exact ⟨by norm_num, by decide, nmcAt599⟩
  · exact ⟨by norm_num, by decide, nmcAt601⟩
  · exact ⟨by norm_num, by decide, nmcAt613⟩
  · exact ⟨by norm_num, by decide, nmcAt617⟩
  · exact ⟨by norm_num, by decide, nmcAt619⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
