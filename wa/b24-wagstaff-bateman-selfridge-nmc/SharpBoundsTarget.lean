/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B24WagstaffBatemanSelfridgeNmcBound (K : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B24WagstaffBatemanSelfridgeNmcBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under wa/b24-wagstaff-bateman-selfridge-nmc/ (exclude .lake/) -/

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

theorem target_bound : B24WagstaffBatemanSelfridgeNmcBound (31 : ℝ) := by
  refine ⟨{3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 73, 79, 83, 97, 101, 113, 127, 131, 137, 149, 157, 167, 173, 181}, by norm_num, ?_⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
