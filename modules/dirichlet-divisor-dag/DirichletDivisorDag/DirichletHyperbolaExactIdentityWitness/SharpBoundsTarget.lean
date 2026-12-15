import DirichletDivisorDag.Specs
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped Classical

namespace DirichletDivisorDag.DirichletHyperbolaExactIdentityWitness


theorem dirichlet_hyperbola_exact_ok : DirichletDivisorDag.Specs.DirichletHyperbolaExactIdentityWitnessSpec := by
  intro N hN
  let m := N.sqrt
  change Specs.divisorSumNat N + m ^ 2 = 2 * ∑ k ∈ Finset.Icc 1 m, N / k
  let I (r : ℕ) := Finset.Icc 1 r
  let S := ((I N) ×ˢ (I N)).filter (fun p => p.1 * p.2 ≤ N)
  have memS (p : ℕ × ℕ) : p ∈ S ↔ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 * p.2 ≤ N := by
    simp only [S, I, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨ha, _⟩, ⟨hb, _⟩⟩, hp⟩
      exact ⟨ha, hb, hp⟩
    · rintro ⟨ha, hb, hp⟩
      exact ⟨⟨⟨ha, (Nat.le_mul_of_pos_right _ (by omega)).trans hp⟩,
        ⟨hb, (Nat.le_mul_of_pos_left _ (by omega)).trans hp⟩⟩, hp⟩
  have hS : S.card = Specs.divisorSumNat N := by
    have hm : Set.MapsTo (fun p : ℕ × ℕ => p.1 * p.2) (↑S : Set (ℕ × ℕ)) (↑(I N) : Set ℕ) := by
      intro p hp
      obtain ⟨ha, hb, hp⟩ := (memS p).mp hp
      exact Finset.mem_Icc.mpr ⟨Nat.mul_pos (by omega) (by omega), hp⟩
    rw [Finset.card_eq_sum_card_fiberwise hm]
    apply Finset.sum_congr rfl
    intro a ha
    have h := Finset.mem_Icc.mp ha
    have hf : S.filter (fun p => p.1 * p.2 = a) = a.divisorsAntidiagonal := by
      ext p
      rw [Finset.mem_filter, memS, Nat.mem_divisorsAntidiagonal]
      constructor
      · exact fun hp => ⟨hp.2, by omega⟩
      · rintro ⟨hp, hne⟩
        have hn : p.1 * p.2 ≠ 0 := by simpa [hp] using hne
        exact ⟨⟨by have := (mul_ne_zero_iff.mp hn).1; omega,
          by have := (mul_ne_zero_iff.mp hn).2; omega, hp ▸ h.2⟩, hp⟩
    rw [hf, ← Nat.map_div_left_divisors, Finset.card_map]
  let A := S.filter (fun p => p.1 ≤ m)
  let B := S.filter (fun p => p.2 ≤ m)
  have memA (p : ℕ × ℕ) : p ∈ A ↔ 1 ≤ p.1 ∧ p.1 ≤ m ∧ 1 ≤ p.2 ∧ p.2 ≤ N / p.1 := by
    rw [show A = S.filter (fun p => p.1 ≤ m) from rfl, Finset.mem_filter, memS]
    constructor
    · rintro ⟨⟨ha, hb, hprod⟩, hm⟩
      exact ⟨ha, hm, hb, (Nat.le_div_iff_mul_le (by omega)).2 (by simpa [Nat.mul_comm] using hprod)⟩
    · rintro ⟨ha, hm, hb, hq⟩
      exact ⟨⟨ha, hb, by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le (by omega)).1 hq⟩, hm⟩
  have hA : A.card = ∑ a ∈ I m, N / a := by
    have hm : Set.MapsTo Prod.fst (↑A : Set (ℕ × ℕ)) (↑(I m) : Set ℕ) := by
      intro p hp
      exact Finset.mem_Icc.mpr ⟨((memA p).mp hp).1, ((memA p).mp hp).2.1⟩
    rw [Finset.card_eq_sum_card_fiberwise hm]
    apply Finset.sum_congr rfl
    intro a ha
    let emb : ℕ ↪ ℕ × ℕ := ⟨Prod.mk a, fun _ _ h => congrArg Prod.snd h⟩
    have hf : A.filter (fun p => p.1 = a) = (I (N / a)).map emb := by
      ext ⟨b,c⟩
      rw [Finset.mem_filter, memA, Finset.mem_map]
      have h := Finset.mem_Icc.mp ha
      change (_ ∧ b = a) ↔ (∃ d ∈ I (N / a), (a,d) = (b,c))
      constructor
      · rintro ⟨⟨_, _, h₁, h₂⟩, rfl⟩
        exact ⟨c, Finset.mem_Icc.mpr ⟨h₁,h₂⟩, rfl⟩
      · rintro ⟨d, hd, hPair⟩
        injection hPair with hab hdc
        subst b
        subst c
        exact ⟨⟨h.1,h.2,(Finset.mem_Icc.mp hd).1,(Finset.mem_Icc.mp hd).2⟩,rfl⟩
    rw [hf, Finset.card_map]
    simp [I]
  have hB : A.map (Equiv.prodComm ℕ ℕ).toEmbedding = B := by
    ext p
    simp only [Finset.mem_map, Equiv.toEmbedding_apply, Equiv.prodComm_apply, B, Finset.mem_filter]
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨hq, hqsmall⟩ := Finset.mem_filter.mp hq
      rw [memS] at hq ⊢
      exact ⟨⟨hq.2.1, hq.1, by simpa [Nat.mul_comm] using hq.2.2⟩, hqsmall⟩
    · rintro ⟨hp, hsmall⟩
      rw [memS] at hp
      exact ⟨p.swap, Finset.mem_filter.mpr ⟨(memS _).mpr
        ⟨hp.2.1, hp.1, by simpa [Nat.mul_comm] using hp.2.2⟩, hsmall⟩, Prod.swap_swap p⟩
  have hUnion : A ∪ B = S := by
    ext p
    simp only [A, B, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h => h.elim And.left And.left, fun hp => ?_⟩
    by_cases h1 : p.1 ≤ m
    · exact Or.inl ⟨hp, h1⟩
    · right
      refine ⟨hp, ?_⟩
      by_contra h2
      have hbig : (m + 1) ^ 2 ≤ p.1 * p.2 := by
        rw [pow_two]
        exact Nat.mul_le_mul (by omega) (by omega)
      exact (not_le_of_gt (Nat.lt_succ_sqrt' N)) (hbig.trans ((memS _).mp hp).2.2)
  have hInter : A ∩ B = (I m) ×ˢ (I m) := by
    ext p
    simp only [A, B, Finset.mem_inter, Finset.mem_filter, memS, I, Finset.mem_product, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨ha, hb, _⟩, h₁⟩, ⟨_, h₂⟩⟩
      exact ⟨⟨ha,h₁⟩,⟨hb,h₂⟩⟩
    · rintro ⟨⟨ha,h₁⟩,⟨hb,h₂⟩⟩
      have hp := (Nat.mul_le_mul h₁ h₂).trans (Nat.sqrt_le N)
      exact ⟨⟨⟨ha,hb,hp⟩,h₁⟩,⟨⟨ha,hb,hp⟩,h₂⟩⟩
  have hCount := Finset.card_union_add_card_inter A B
  rw [hUnion, hInter, hS, ← hB, Finset.card_map, hA, Finset.card_product] at hCount
  simpa [I, pow_two, two_mul] using hCount

end DirichletDivisorDag.DirichletHyperbolaExactIdentityWitness
