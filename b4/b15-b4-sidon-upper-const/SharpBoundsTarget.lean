/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B15B4SidonUpperConstBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B15B4SidonUpperConstBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/b4/b15-b4-sidon-upper-const/ (exclude .lake/) -/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Multiset.Sort
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Green (2001) upper constant `C` for `B₄` (4-sum Sidon) sets:
    if all unordered 4-term sums from `A ⊆ {1..N}` are distinct, then `|A| ≤ (C + o(1)) N^(1/4)`
    (Green 2001: `C = 2.0679`). -/
def B15B4SidonUpperConstBound (C : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, 1 ≤ N0 ∧ ∀ (N : ℕ) (A : Finset ℕ), N0 ≤ N → A ⊆ Finset.Icc 1 N →
    (∀ a1 a2 a3 a4 b1 b2 b3 b4 : ℕ,
      a1 ∈ A → a2 ∈ A → a3 ∈ A → a4 ∈ A → b1 ∈ A → b2 ∈ A → b3 ∈ A → b4 ∈ A →
      a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → b1 ≤ b2 → b2 ≤ b3 → b3 ≤ b4 →
      a1 + a2 + a3 + a4 = b1 + b2 + b3 + b4 → a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4) →
      (A.card : ℝ) ≤ (C + ε) * (N : ℝ) ^ ((1 : ℝ) / 4)

private def B4 (A : Finset ℕ) : Prop :=
  ∀ a1 a2 a3 a4 b1 b2 b3 b4 : ℕ,
    a1 ∈ A → a2 ∈ A → a3 ∈ A → a4 ∈ A →
    b1 ∈ A → b2 ∈ A → b3 ∈ A → b4 ∈ A →
    a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → b1 ≤ b2 → b2 ≤ b3 → b3 ≤ b4 →
    a1+a2+a3+a4=b1+b2+b3+b4 → a1=b1 ∧ a2=b2 ∧ a3=b3 ∧ a4=b4

private theorem listFour (l : List ℕ) (h : l.length = 4) :
    ∃ a b c d, l = [a,b,c,d] := by
  match l with
  | [a,b,c,d] => exact ⟨a,b,c,d,rfl⟩
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at h

private theorem sumMultisetInjective (A : Finset ℕ) (hA : B4 A)
    (s t : Multiset ℕ) (hs : s.card = 4) (ht : t.card = 4)
    (hmemS : ∀ a ∈ s, a ∈ A) (hmemT : ∀ a ∈ t, a ∈ A) (he : s.sum = t.sum) :
    s = t := by
  let ls := s.sort (· ≤ ·)
  let lt := t.sort (· ≤ ·)
  have hls : ls.length = 4 := (Multiset.length_sort (· ≤ ·)).trans hs
  have hlt : lt.length = 4 := (Multiset.length_sort (· ≤ ·)).trans ht
  have hps : ls.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  have hpt : lt.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  have hcs : (ls : Multiset ℕ) = s := Multiset.sort_eq _ _
  have hct : (lt : Multiset ℕ) = t := Multiset.sort_eq _ _
  have hmS (a : ℕ) (ha : a ∈ ls) : a ∈ A := hmemS a ((Multiset.mem_sort (· ≤ ·)).mp ha)
  have hmT (a : ℕ) (ha : a ∈ lt) : a ∈ A := hmemT a ((Multiset.mem_sort (· ≤ ·)).mp ha)
  obtain ⟨a,b,c,d,hl⟩ := listFour ls hls
  obtain ⟨e,f,g,k,hr⟩ := listFour lt hlt
  have hlm : (↑([a,b,c,d] : List ℕ) : Multiset ℕ) = s := hl ▸ hcs
  have hrm : (↑([e,f,g,k] : List ℕ) : Multiset ℕ) = t := hr ▸ hct
  have hS : a+b+c+d=e+f+g+k := by
    have hs' := congrArg Multiset.sum hlm
    have ht' := congrArg Multiset.sum hrm
    simp only [Multiset.sum_coe,List.sum_cons,List.sum_nil,add_zero] at hs' ht'
    omega
  rw [hl] at hps hmS
  rw [hr] at hpt hmT
  simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,
    forall_eq, and_true] at hps hpt
  have z := hA a b c d e f g k (hmS _ (by simp)) (hmS _ (by simp))
    (hmS _ (by simp)) (hmS _ (by simp)) (hmT _ (by simp)) (hmT _ (by simp))
    (hmT _ (by simp)) (hmT _ (by simp)) (by tauto) (by tauto) (by tauto)
    (by tauto) (by tauto) (by tauto) hS
  rcases z with ⟨rfl,rfl,rfl,rfl⟩
  exact hlm.symm.trans hrm

private theorem signedPairCount (N : ℕ) (A : Finset ℕ)
    (hA : A ⊆ Finset.Icc 1 N) (hB : B4 A) :
    6 * A.card.choose 4 ≤ 4*N+1 := by
  classical
  let D : Finset (Σ _ : Finset ℕ, Finset ℕ) := (A.powersetCard 4).sigma (fun S => S.powersetCard 2)
  let f (p : Σ _ : Finset ℕ, Finset ℕ) : ℤ :=
    (p.2.sum id : ℕ) - ((p.1 \ p.2).sum id : ℕ)
  have props (p : Σ _ : Finset ℕ, Finset ℕ) (hp : p ∈ D) :
      p.1 ⊆ A ∧ p.2 ⊆ p.1 ∧ p.2.card = 2 ∧ (p.1 \ p.2).card = 2 := by
    have h := Finset.mem_sigma.mp hp
    have h₁ := Finset.mem_powersetCard.mp h.1
    have h₂ := Finset.mem_powersetCard.mp h.2
    exact ⟨h₁.1,h₂.1,h₂.2,by rw [Finset.card_sdiff_of_subset h₂.1,h₁.2,h₂.2]⟩
  have hsum (s : Finset ℕ) (hs : s ⊆ A) (hc : s.card = 2) : s.sum id ≤ 2*N := by
    calc
      s.sum id ≤ ∑ _ ∈ s,N := Finset.sum_le_sum fun a ha => (Finset.mem_Icc.mp (hA (hs ha))).2
      _ = 2*N := by simp [hc]
  have hR : D.image f ⊆ Finset.Icc (-(2*(N:ℤ))) (2*(N:ℤ)) := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hpA,hpS,hpc,hpdc⟩ := props p hp
    have h₁ := hsum p.2 (hpS.trans hpA) hpc
    have h₂ := hsum (p.1 \ p.2) (Finset.sdiff_subset.trans hpA) hpdc
    apply Finset.mem_Icc.mpr
    dsimp [f]
    omega
  have hinj : Set.InjOn f (↑D : Set (Σ _ : Finset ℕ, Finset ℕ)) := by
    intro p hp q hq he
    obtain ⟨hpA,hpS,hpc,hpdc⟩ := props p hp
    obtain ⟨hqA,hqS,hqc,hqdc⟩ := props q hq
    have hEq : p.2.val + (q.1 \ q.2).val = q.2.val + (p.1 \ p.2).val := by
      apply sumMultisetInjective A hB
      · rw [Multiset.card_add]
        change p.2.card + (q.1 \ q.2).card = 4
        omega
      · rw [Multiset.card_add]
        change q.2.card + (p.1 \ p.2).card = 4
        omega
      · intro a ha
        rcases Multiset.mem_add.mp ha with h | h
        · exact hpA (hpS h)
        · exact hqA (Finset.mem_sdiff.mp h).1
      · intro a ha
        rcases Multiset.mem_add.mp ha with h | h
        · exact hqA (hqS h)
        · exact hpA (Finset.mem_sdiff.mp h).1
      · rw [Multiset.sum_add,Multiset.sum_add]
        simp only [Finset.sum_val]
        dsimp [f] at he
        omega
    have subOf (s t u v : Finset ℕ)
        (h : s.val+(v\t).val=t.val+(u\s).val) : s ⊆ t := by
      intro a ha
      have hm : a ∈ s.val+(v\t).val := Multiset.mem_add.mpr (Or.inl ha)
      rw [h] at hm
      rcases Multiset.mem_add.mp hm with ht | hbad
      · exact ht
      · exact ((Finset.mem_sdiff.mp hbad).2 ha).elim
    have hS : p.2=q.2 := Finset.Subset.antisymm (subOf _ _ _ _ hEq) (subOf _ _ _ _ hEq.symm)
    have hD : q.1\q.2=p.1\p.2 := by
      have hh : p.2.val = q.2.val := congrArg Finset.val hS
      exact Finset.val_injective (Multiset.add_right_inj.mp (hh ▸ hEq))
    have h1 : p.1=q.1 := by
      calc
        p.1 = (p.1\p.2) ∪ p.2 := (Finset.sdiff_union_of_subset hpS).symm
        _ = (q.1\q.2) ∪ q.2 := congrArg₂ (· ∪ ·) hD.symm hS
        _ = q.1 := Finset.sdiff_union_of_subset hqS
    exact Sigma.ext h1 (heq_of_eq hS)
  have hC : D.card = 6*A.card.choose 4 := by
    change ((A.powersetCard 4).sigma (fun S => S.powersetCard 2)).card = _
    rw [Finset.card_sigma]
    calc
      (∑ S ∈ A.powersetCard 4,(S.powersetCard 2).card) = ∑ _ ∈ A.powersetCard 4,6 := by
        apply Finset.sum_congr rfl
        intro S hS
        rw [Finset.card_powersetCard,(Finset.mem_powersetCard.mp hS).2]
        decide
      _ = 6*A.card.choose 4 := by simp [Finset.card_powersetCard,Nat.mul_comm]
  have hL := Finset.card_le_card hR
  rw [Finset.card_image_of_injOn hinj,hC,Int.card_Icc] at hL
  omega

private theorem fourthRootBound (N : ℕ) (k : ℕ) (hN : 1 ≤ N)
    (hk : 6 * k.choose 4 ≤ 4*N+1) :
    (k:ℝ) ≤ 2*(N:ℝ)^((1:ℝ)/4)+4 := by
  let r : ℝ := (N:ℝ)^((1:ℝ)/4)
  have hr0 : 0 ≤ r := by positivity
  have hr4 : r^4 = (N:ℝ) := by
    dsimp [r]
    rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity : 0 ≤ (N:ℝ))]
    norm_num
  have hr1 : 1 ≤ r := by
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) hr0
    rw [hr4,one_pow]
    exact_mod_cast hN
  by_cases hk3 : k ≤ 3
  · have hk3R : (k:ℝ) ≤ 3 := by exact_mod_cast hk3
    change (k:ℝ) ≤ 2*r+4
    linarith only [hk3R,hr1]
  have hdesc : k.descFactorial 4 ≤ 16*N+4 := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    norm_num [Nat.factorial]
    omega
  have hprod : (k-3)*(k-2)*(k-1)*k ≤ 16*N+4 := by
    simpa [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.mul_assoc] using hdesc
  have hk3' : 3 ≤ k := by omega
  have hk2' : 2 ≤ k := by omega
  have hk1' : 1 ≤ k := by omega
  have hReal : ((k:ℝ)-3)*((k:ℝ)-2)*((k:ℝ)-1)*(k:ℝ) ≤ 16*(N:ℝ)+4 := by
    have hp : (((k-3)*(k-2)*(k-1)*k : ℕ):ℝ) ≤ ((16*N+4:ℕ):ℝ) := by exact_mod_cast hprod
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub hk3',Nat.cast_sub hk2',
      Nat.cast_sub hk1',Nat.cast_ofNat,Nat.cast_one] using hp
  have hkR : (3:ℝ) ≤ k := by exact_mod_cast hk3'
  have hL : ((k:ℝ)-3)^4 ≤ ((k:ℝ)-3)*((k:ℝ)-2)*((k:ℝ)-1)*(k:ℝ) := by
    rw [show ((k:ℝ)-3)^4 = ((k:ℝ)-3)*((k:ℝ)-3)*((k:ℝ)-3)*((k:ℝ)-3) by ring]
    have h3 : 0 ≤ (k:ℝ)-3 := by linarith only [hkR]
    have h2 : 0 ≤ (k:ℝ)-2 := by linarith only [hkR]
    have h1 : 0 ≤ (k:ℝ)-1 := by linarith only [hkR]
    gcongr <;> linarith only [hkR]
  have hU : 16*(N:ℝ)+4 ≤ (2*r+1)^4 := by
    rw [←hr4]
    have h₁ : 1 ≤ r^2 := by nlinarith only [hr1,sq_nonneg (r-1)]
    have h₂ : 0 ≤ r^3 := by positivity
    nlinarith only [h₁,h₂,hr1]
  have hK := le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity : 0 ≤ 2*r+1)
    (hL.trans (hReal.trans hU))
  change (k:ℝ) ≤ 2*r+4
  linarith only [hK]

theorem target_bound : B15B4SidonUpperConstBound (2) := by
  intro ε hε
  obtain ⟨m,hm⟩ := exists_nat_gt ((4/ε)^4)
  refine ⟨max m 1, le_max_right _ _, ?_⟩
  intro N A hN hA hB
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hk := fourthRootBound N A.card hN1 (signedPairCount N A hA hB)
  let r : ℝ := (N:ℝ)^((1:ℝ)/4)
  have hr0 : 0 ≤ r := by positivity
  have hr4 : r^4 = (N:ℝ) := by
    dsimp [r]
    rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity : 0 ≤ (N:ℝ))]
    norm_num
  have hNm : (m:ℝ) ≤ (N:ℝ) := by exact_mod_cast ((le_max_left m 1).trans hN)
  have h₄ : 4/ε ≤ r := by
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) hr0
    rw [hr4]
    exact hm.le.trans hNm
  have h := (div_le_iff₀ hε).mp h₄
  change (A.card:ℝ) ≤ (2+ε)*r
  change (A.card:ℝ) ≤ 2*r+4 at hk
  nlinarith only [h,hk]

#print axioms target_bound

end SharpBounds
