import Mathlib.Basic.Real.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.SpecificGroups.ZGroup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.NormNum.Prime

namespace SharpBounds

/-- Maximum Solvable Galois Group Order Threshold Where Artin L-Functions Divide Dedekind Zeta Quotients (`Every finite group G of order <= C except A_5 (>24) is solvable, so characters are monomial / virtual Dedekind`). -/
def target_pred (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ (G : Type) [Group G] [Fintype G], (Fintype.card G : ℝ) ≤ C → IsSolvable G

end SharpBounds

namespace SharpBounds

private theorem boundDivisor {n p : ℕ} (hn : 0 < n)
    (h : ∀ k : Fin (n+1), k.val ∣ n → k.val % p = 1 → k.val ≤ 4) :
    ∀ k : ℕ, k ∣ n → k % p = 1 → k ≤ 4 := by
  intro k hkn hk
  exact h ⟨k, Nat.lt_succ_of_le (Nat.le_of_dvd hn hkn)⟩ hkn hk

/-- The orders at most 59 are either squarefree, 56, or have a prime whose
    possible Sylow counts from the congruence and divisibility are at most four. -/
private theorem smallOrderArithmetic (n : ℕ) (h₂ : 2 ≤ n) (h₅₉ : n ≤ 59) :
    Squarefree n ∨ n = 56 ∨ ∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧
      ∀ k : ℕ, k ∣ n → k % p = 1 → k ≤ 4 := by
  interval_cases n
  · exact Or.inr (Or.inr ⟨2, by norm_num, by decide, boundDivisor (by decide) (by decide)⟩)
  · exact Or.inr (Or.inr ⟨3, by norm_num, by decide, boundDivisor (by decide) (by decide)⟩)
  · exact Or.inr (Or.inr ⟨2, by norm_num, by decide, boundDivisor (by decide) (by decide)⟩)
  · exact Or.inr (Or.inr ⟨5, by norm_num, by decide, boundDivisor (by decide) (by decide)⟩)
  · exact Or.inr (Or.inr ⟨3, by norm_num, by decide, boundDivisor (by decide) (by decide)⟩)
  · exact Or.inr (Or.inr ⟨7, by norm_num, by decide, boundDivisor (by decide) (by decide)⟩)
  · exact Or.inr (Or.inr ⟨2, by norm_num, by decide, boundDivisor (by decide) (by decide)⟩)
  · exact Or.inr (Or.inr ⟨3, by norm_num, by decide, boundDivisor (by decide) (by decide)⟩)
  · exact Or.inr (Or.inr ⟨5, by norm_num, by decide, boundDivisor (by decide) (by decide)⟩)
  · exact Or.inr (Or.inr ⟨11, by norm_num, by decide, boundDivisor (by decide) (by decide)⟩)
  · exact Or.inr (Or.inr ⟨2, by norm_num, by decide, boundDivisor (by decide) (by decide)⟩)
  · exact Or.inr (Or.inr ⟨13, by norm_num, by decide, boundDivisor (by decide) (by decide)⟩)
  · exact Or.inr (Or.inr ⟨7, by norm_num, by decide, boundDivisor (by decide) (by decide)⟩)
  · exact Or.inr (Or.inr ⟨3, by norm_num, by decide, boundDivisor (by decide) (by decide)⟩)
  · exact Or.inr (Or.inr ⟨2, by norm_num, by decide, boundDivisor (by decide) (by decide)⟩)
  · exact Or.inr (Or.inr ⟨17, by norm_num, by decide, boundDivisor (by decide) (by decide)⟩)
  · exact Or.inr (Or.inr ⟨3, by norm_num, by decide, boundDivisor (by decide) (by decide)⟩)
  · exact Or.inr (Or.inr ⟨19, by norm_num, by decide, boundDivisor (by decide) (by decide)⟩)
  · exact Or.inr (Or.inr ⟨5, by norm_num, by decide, boundDivisor (by decide) (by decide)⟩)
  · exact Or.inr (Or.inr ⟨7, by norm_num, by decide, boundDivisor (by decide) (by decide)⟩)
  · exact Or.inr (Or.inr ⟨11, by norm_num, by decide, boundDivisor (by decide) (by decide)⟩)
  · exact Or.inr (Or.inr ⟨23, by norm_num, by decide, boundDivisor (by decide) (by decide)⟩)
  · exact Or.inr (Or.inr ⟨2, by norm_num, by decide, boundDivisor (by decide) (by decide)⟩)
  · exact Or.inr (Or.inr ⟨5, by norm_num, by decide, boundDivisor (by decide) (by decide)⟩)
  · exact Or.inr (Or.inr ⟨13, by norm_num, by decide, boundDivisor (by decide) (by decide)⟩)
  · exact Or.inr (Or.inr ⟨3, by norm_num, by decide, boundDivisor (by decide) (by decide)⟩)
  · exact Or.inr (Or.inr ⟨7, by norm_num, by decide, boundDivisor (by decide) (by decide)⟩)
  · exact Or.inr (Or.inr ⟨29, by norm_num, by decide, boundDivisor (by decide) (by decide)⟩)
  · apply Or.inl
    change Squarefree (2 * (3 * 5) : ℕ)
    exact (Nat.squarefree_mul (by decide : Nat.Coprime 2 15)).mpr
      ⟨(by norm_num : Nat.Prime 2).squarefree,
        (Nat.squarefree_mul (by decide : Nat.Coprime 3 5)).mpr
          ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 5).squarefree⟩⟩
  · exact Or.inr (Or.inr ⟨31, by norm_num, by decide, boundDivisor (by decide) (by decide)⟩)
  · exact Or.inr (Or.inr ⟨2, by norm_num, by decide, boundDivisor (by decide) (by decide)⟩)
  · exact Or.inr (Or.inr ⟨3, by norm_num, by decide, boundDivisor (by decide) (by decide)⟩)
  · exact Or.inr (Or.inr ⟨17, by norm_num, by decide, boundDivisor (by decide) (by decide)⟩)
  · exact Or.inr (Or.inr ⟨5, by norm_num, by decide, boundDivisor (by decide) (by decide)⟩)
  · exact Or.inr (Or.inr ⟨3, by norm_num, by decide, boundDivisor (by decide) (by decide)⟩)
  · exact Or.inr (Or.inr ⟨37, by norm_num, by decide, boundDivisor (by decide) (by decide)⟩)
  · exact Or.inr (Or.inr ⟨19, by norm_num, by decide, boundDivisor (by decide) (by decide)⟩)
  · exact Or.inr (Or.inr ⟨13, by norm_num, by decide, boundDivisor (by decide) (by decide)⟩)
  · exact Or.inr (Or.inr ⟨5, by norm_num, by decide, boundDivisor (by decide) (by decide)⟩)
  · exact Or.inr (Or.inr ⟨41, by norm_num, by decide, boundDivisor (by decide) (by decide)⟩)
  · exact Or.inr (Or.inr ⟨7, by norm_num, by decide, boundDivisor (by decide) (by decide)⟩)
  · exact Or.inr (Or.inr ⟨43, by norm_num, by decide, boundDivisor (by decide) (by decide)⟩)
  · exact Or.inr (Or.inr ⟨11, by norm_num, by decide, boundDivisor (by decide) (by decide)⟩)
  · exact Or.inr (Or.inr ⟨3, by norm_num, by decide, boundDivisor (by decide) (by decide)⟩)
  · exact Or.inr (Or.inr ⟨23, by norm_num, by decide, boundDivisor (by decide) (by decide)⟩)
  · exact Or.inr (Or.inr ⟨47, by norm_num, by decide, boundDivisor (by decide) (by decide)⟩)
  · exact Or.inr (Or.inr ⟨2, by norm_num, by decide, boundDivisor (by decide) (by decide)⟩)
  · exact Or.inr (Or.inr ⟨7, by norm_num, by decide, boundDivisor (by decide) (by decide)⟩)
  · exact Or.inr (Or.inr ⟨5, by norm_num, by decide, boundDivisor (by decide) (by decide)⟩)
  · exact Or.inr (Or.inr ⟨3, by norm_num, by decide, boundDivisor (by decide) (by decide)⟩)
  · exact Or.inr (Or.inr ⟨13, by norm_num, by decide, boundDivisor (by decide) (by decide)⟩)
  · exact Or.inr (Or.inr ⟨53, by norm_num, by decide, boundDivisor (by decide) (by decide)⟩)
  · exact Or.inr (Or.inr ⟨3, by norm_num, by decide, boundDivisor (by decide) (by decide)⟩)
  · exact Or.inr (Or.inr ⟨11, by norm_num, by decide, boundDivisor (by decide) (by decide)⟩)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨19, by norm_num, by decide, boundDivisor (by decide) (by decide)⟩)
  · exact Or.inr (Or.inr ⟨29, by norm_num, by decide, boundDivisor (by decide) (by decide)⟩)
  · exact Or.inr (Or.inr ⟨59, by norm_num, by decide, boundDivisor (by decide) (by decide)⟩)


private theorem smallPermutationGroupSolvable (X : Type) [Finite X] (hX : Nat.card X ≤ 4) :
    Group.IsSolvable (Equiv.Perm X) := by
  classical
  letI : Fintype X := Fintype.ofFinite X
  let sign : Equiv.Perm X →* ℤˣ := Equiv.Perm.sign
  letI : Group.IsSolvable sign.ker := alternatingGroup.isSolvable hX
  exact Group.isSolvable_of_ker_le_range sign.ker.subtype sign
    (fun x hx => ⟨⟨x,hx⟩,rfl⟩)


private theorem orderFiftySixSolvable {G : Type} [Group G] [Finite G]
    (hG : Nat.card G = 56) : Group.IsSolvable G := by
  classical
  letI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  let P : Sylow 7 G := default
  have hfac : (56 : ℕ).factorization 7 = 1 := by
    rw [show (56 : ℕ) = 7 * 8 by decide, Nat.factorization_mul (by decide) (by decide),
      Finsupp.add_apply, (by norm_num : Nat.Prime 7).factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬7 ∣ 8)]
  have hPcard : Nat.card P.1 = 7 := by rw [P.card_eq_multiplicity, hG, hfac, pow_one]
  have hPidx : P.1.index = 8 := by
    have hh := P.1.card_mul_index
    rw [hG, hPcard] at hh
    omega
  letI : Group.IsNilpotent P.1 := P.isPGroup.isNilpotent
  have hAmong : Nat.card (Sylow 7 G) = 1 ∨ Nat.card (Sylow 7 G) = 8 := by
    have hdvd : Nat.card (Sylow 7 G) ∣ 56 :=
      hG ▸ P.card_dvd_index.trans P.1.index_dvd_card
    have hmod : Nat.card (Sylow 7 G) % 7 = 1 := by
      simpa only [Nat.ModEq, show (1 : ℕ) % 7 = 1 by decide] using card_sylow_modEq_one 7 G
    have htest : ∀ k : Fin 57, k.val ∣ 56 → k.val % 7 = 1 → k.val = 1 ∨ k.val = 8 := by
      decide
    exact htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hdvd)⟩ hdvd hmod
  letI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  rcases hAmong with hone | height
  · letI : Subsingleton (Sylow 7 G) := Finite.card_le_one_iff_subsingleton.mp hone.le
    letI : P.1.Normal := Sylow.normal_of_subsingleton P
    have hQCard : Nat.card (G ⧸ P.1) = 2 ^ 3 := by rw [← P.1.index_eq_card, hPidx]; rfl
    letI : Group.IsNilpotent (G ⧸ P.1) := (IsPGroup.of_card hQCard).isNilpotent
    exact Group.isSolvable_of_subgroup_quotient P.1
  · let N := Subgroup.normalizer (P : Set G)
    have hNidx : N.index = 8 := (P.card_eq_index_normalizer).symm.trans height
    have hRel : P.1.relIndex N = 1 := by
      have hh := Subgroup.relIndex_mul_index (show P.1 ≤ N from Subgroup.le_normalizer)
      rw [hNidx, hPidx] at hh
      omega
    have hNc : N ≤ Subgroup.centralizer (P : Set G) :=
      (Subgroup.relIndex_eq_one.mp hRel).trans
        (Subgroup.le_centralizer_iff_isMulCommutative.mpr
          (isCyclic_of_prime_card hPcard).isMulCommutative)
    let transfer := MonoidHom.transferSylow P hNc
    have hK : Nat.card transfer.ker = 2 ^ 3 := by
      rw [← (MonoidHom.ker_transferSylow_isComplement' P hNc).index_eq_card, hPidx]
      rfl
    letI : Group.IsNilpotent transfer.ker := (IsPGroup.of_card hK).isNilpotent
    exact Group.isSolvable_of_ker_le_range transfer.ker.subtype transfer
      (fun x hx => ⟨⟨x,hx⟩,rfl⟩)

/-- The bound is sharp: A₅ has order 60 and is not solvable. -/
theorem orderSixtyObstruction :
    Nat.card (alternatingGroup (Fin 5)) = 60 ∧ ¬ Group.IsSolvable (alternatingGroup (Fin 5)) := by
  refine ⟨?_, ?_⟩
  · rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]
    decide
  intro h
  let sign : Equiv.Perm (Fin 5) →* ℤˣ := Equiv.Perm.sign
  letI : Group.IsSolvable sign.ker := h
  exact Equiv.Perm.not_isSolvable_fin_5
    (Group.isSolvable_of_ker_le_range sign.ker.subtype sign (fun x hx => ⟨⟨x,hx⟩,rfl⟩))

/-- A Sylow action or a normal Sylow subgroup reduces a small group to a
    solvable kernel and quotient. The proof is uniform over all groups. -/
theorem solvableUpTo59 (n : ℕ) :
    ∀ (G : Type) [Group G] [Finite G], Nat.card G = n → n ≤ 59 → Group.IsSolvable G := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ hG h59
    classical
    by_cases h1 : n ≤ 1
    · letI : Subsingleton G :=
        (Finite.card_le_one_iff_subsingleton (α := G)).mp (hG.symm ▸ h1)
      infer_instance
    have h2 : 2 ≤ n := by omega
    rcases smallOrderArithmetic n h2 h59 with hsq | h56 | ⟨p,hp,hpn,hbound⟩
    · letI : IsZGroup G := IsZGroup.of_squarefree (hG.symm ▸ hsq)
      infer_instance
    · exact orderFiftySixSolvable (hG.trans h56)
    letI : Fact p.Prime := ⟨hp⟩
    let P : Sylow p G := default
    have hdvd : Nat.card (Sylow p G) ∣ n :=
      hG ▸ P.card_dvd_index.trans P.1.index_dvd_card
    have hmod : Nat.card (Sylow p G) % p = 1 := by
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] using card_sylow_modEq_one p G
    have hSyl := hbound _ hdvd hmod
    by_cases hSingle : Nat.card (Sylow p G) ≤ 1
    · letI : Subsingleton (Sylow p G) := Finite.card_le_one_iff_subsingleton.mp hSingle
      letI : P.1.Normal := Sylow.normal_of_subsingleton P
      letI : Group.IsNilpotent P.1 := P.isPGroup.isNilpotent
      have hmul : Nat.card P.1 * P.1.index = n := P.1.card_mul_index.trans hG
      have hpCard : p ∣ Nat.card P.1 :=
        (hp.dvd_mul.mp (hmul.symm ▸ hpn)).resolve_right P.not_dvd_index
      have hCard : 2 ≤ Nat.card P.1 := hp.two_le.trans (Nat.le_of_dvd Nat.card_pos hpCard)
      have hindex : P.1.index < n := by
        have hh := Nat.mul_le_mul_right P.1.index hCard
        have hpos := P.1.index_pos
        omega
      have hLt : Nat.card (G ⧸ P.1) < n := P.1.index_eq_card ▸ hindex
      letI : Group.IsSolvable (G ⧸ P.1) := ih _ hLt _ rfl (hLt.le.trans h59)
      exact Group.isSolvable_of_subgroup_quotient P.1
    · letI : Nontrivial (Sylow p G) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
      let ρ : G →* Equiv.Perm (Sylow p G) := MulAction.toPermHom G (Sylow p G)
      have hProper : ρ.ker ≠ ⊤ := by
        intro hTop
        obtain ⟨Q,hQ⟩ := exists_ne P
        obtain ⟨g,hg⟩ := MulAction.exists_smul_eq G P Q
        have hk : g ∈ ρ.ker := hTop ▸ (show g ∈ (⊤ : Subgroup G) from trivial)
        have hone := MonoidHom.mem_ker.mp hk
        have he : g • P = P := by
          change ρ g P = P
          rw [hone]
          rfl
        exact hQ (hg.symm.trans he)
      have hkLt : Nat.card ρ.ker < n := by
        have hmul : Nat.card ρ.ker * ρ.ker.index = n := ρ.ker.card_mul_index.trans hG
        have hi := ρ.ker.one_lt_index_of_ne_top hProper
        have hpos : 0 < Nat.card ρ.ker := Nat.card_pos
        have hh := Nat.mul_le_mul_left (Nat.card ρ.ker) (show 2 ≤ ρ.ker.index by omega)
        omega
      letI : Group.IsSolvable ρ.ker := ih _ hkLt _ rfl (hkLt.le.trans h59)
      letI : Group.IsSolvable (Equiv.Perm (Sylow p G)) := smallPermutationGroupSolvable _ hSyl
      exact Group.isSolvable_of_ker_le_range ρ.ker.subtype ρ (fun x hx => ⟨⟨x,hx⟩,rfl⟩)

theorem target_bound : target_pred (59 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  intro G _ _ hG
  have h59 : Fintype.card G ≤ 59 := by exact_mod_cast hG
  have hNat : Nat.card G ≤ 59 := by simpa only [Nat.card_eq_fintype_card] using h59
  exact solvableUpTo59 (Nat.card G) G rfl hNat

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.orderSixtyObstruction
