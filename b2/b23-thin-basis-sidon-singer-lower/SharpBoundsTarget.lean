/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B23ThinBasisSidonSingerLowerBound (c : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B23ThinBasisSidonSingerLowerBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/th/b23-thin-basis-sidon-singer-lower/ (exclude .lake/) -/

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Airtight Mathlib-bound spec: for every `ε > 0`, infinitely many `N` admit a Sidon subset
    `A ⊆ {1,…,N}` (`a + b = c + d ⇒ {a,b} = {c,d}`) with `|A| ≥ (c - ε) * √N` (Singer: `c = 1`). -/
def B23ThinBasisSidonSingerLowerBound (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ M : ℕ,
    ∃ (N : ℕ) (A : Finset ℕ), M ≤ N ∧ (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) ∧
      (∀ a ∈ A, ∀ b ∈ A, ∀ x ∈ A, ∀ y ∈ A, a + b = x + y → (a = x ∧ b = y) ∨ (a = y ∧ b = x)) ∧
      (c - ε) * Real.sqrt (N : ℝ) ≤ (A.card : ℝ)

private theorem distinctRoots {F : Type*} [Field F] (a b c d : F)
    (hs : a+b=c+d) (hp : a*b=c*d) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have hz : (a-c)*(a-d)=0 := by linear_combination a*hs-hp
  rcases mul_eq_zero.mp hz with h | h
  · have ha := sub_eq_zero.mp h
    exact Or.inl ⟨ha,add_left_cancel (ha ▸ hs)⟩
  · have ha := sub_eq_zero.mp h
    exact Or.inr ⟨ha,add_left_cancel ((ha ▸ hs).trans (add_comm _ _))⟩

private theorem productRoots {F K : Type*} [Field F] [Field K]
    (f : F →+* K) (g : K) (hg : ∀ a : F, f a ≠ g) (a b c d : F)
    (h : (g+f a)*(g+f b)=(g+f c)*(g+f d)) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have hlin : g * f (a+b-(c+d)) = f (c*d-a*b) := by
    simp only [map_sub,map_add,map_mul]
    linear_combination h
  have hs : a+b=c+d := by
    by_contra hne
    have hn : f (a+b-(c+d)) ≠ 0 := fun he => hne (sub_eq_zero.mp (f.map_eq_zero_iff.mp he))
    apply hg ((c*d-a*b)/(a+b-(c+d)))
    rw [map_div₀]
    exact (div_eq_iff hn).2 hlin.symm
  have hp : a*b=c*d := by
    rw [hs,sub_self,map_zero,mul_zero] at hlin
    exact (sub_eq_zero.mp (f.map_eq_zero_iff.mp hlin.symm)).symm
  exact distinctRoots a b c d hs hp

private theorem primeSidon (p : ℕ) (hp : p.Prime) :
    ∃ A : Finset ℕ, A.card = p ∧ (∀ a ∈ A, 1 ≤ a ∧ a ≤ p^2) ∧
      (∀ a ∈ A, ∀ b ∈ A, ∀ x ∈ A, ∀ y ∈ A, a+b=x+y →
        (a=x ∧ b=y) ∨ (a=y ∧ b=x)) := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p 2
  let f := algebraMap (ZMod p) F
  have hcard : Nat.card F = p^2 := GaloisField.card p 2 (by decide : (2:ℕ) ≠ 0)
  obtain ⟨g,hg⟩ := IsCyclic.exists_monoid_generator (α := Fˣ)
  have hgO : orderOf g = p^2-1 := by
    rw [orderOf_eq_card_of_forall_mem_powers hg,Nat.card_units,hcard]
  have hp2 := hp.two_le
  have hpPow : p+1 ≤ p^2 := by nlinarith
  have hgOut : ∀ c : ZMod p, f c ≠ (g : F) := by
    intro c he
    have hc : c ≠ 0 := by
      intro h
      rw [h,map_zero] at he
      exact g.ne_zero he.symm
    have h1 : (g : F)^(p-1)=1 := by
      rw [←he,←map_pow, ZMod.pow_card_sub_one_eq_one hc,map_one]
    have hU : g^(p-1)=1 := Units.ext (by simpa only [Units.val_pow_eq_pow_val,Units.val_one] using h1)
    have hD : orderOf g ∣ p-1 := orderOf_dvd_of_pow_eq_one hU
    have hh := Nat.le_of_dvd (show 0 < p-1 by omega) hD
    omega
  have hPow (c : ZMod p) :
      ∃ n : ℕ, n < orderOf g ∧ (g:F)^n = (g:F) + f c := by
    have hn : (g:F)+f c ≠ 0 := by
      intro h
      apply hgOut (-c)
      rw [map_neg]
      exact neg_eq_iff_add_eq_zero.mpr (by simpa only [add_comm] using h)
    let u := Units.mk0 ((g:F)+f c) hn
    obtain ⟨n,he⟩ := hg u
    have hu : g^(n % orderOf g)=u := (pow_mod_orderOf g n).trans he
    refine ⟨n % orderOf g, Nat.mod_lt _ (orderOf_pos g), ?_⟩
    simpa only [Units.val_pow_eq_pow_val,u,Units.val_mk0] using congrArg (fun v : Fˣ => (v:F)) hu
  let e : ZMod p → ℕ := fun c => (hPow c).choose + 1
  have hf (c : ZMod p) : (g:F)^((hPow c).choose) = (g:F)+f c := (hPow c).choose_spec.2
  have hInj : Function.Injective e := by
    intro a b h
    have h' : (hPow a).choose = (hPow b).choose := Nat.add_right_cancel h
    exact f.injective (add_left_cancel ((hf a).symm.trans (h' ▸ hf b)))
  let A := Finset.univ.image e
  refine ⟨A, ?_, ?_, ?_⟩
  · simp [A,Finset.card_image_of_injective _ hInj,ZMod.card p]
  · intro a ha
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp ha
    have hB := (hPow c).choose_spec.1
    change 1 ≤ (hPow c).choose + 1 ∧ (hPow c).choose + 1 ≤ p^2
    omega
  · intro a ha b hb c hc d hd he
    obtain ⟨a',_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b',_,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨c',_,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨d',_,rfl⟩ := Finset.mem_image.mp hd
    have hS : (hPow a').choose+(hPow b').choose = (hPow c').choose+(hPow d').choose := by
      dsimp [e] at he
      omega
    have hu := congrArg (fun n : ℕ => (g:F)^n) hS
    simp only [pow_add,hf] at hu
    rcases productRoots f (g:F) hgOut a' b' c' d' hu with h | h
    · exact Or.inl ⟨congrArg e h.1,congrArg e h.2⟩
    · exact Or.inr ⟨congrArg e h.1,congrArg e h.2⟩

theorem target_bound : B23ThinBasisSidonSingerLowerBound (1) := by
  intro ε hε M
  obtain ⟨p,hpM,hp⟩ := Nat.exists_infinite_primes M
  obtain ⟨A,hA,hr,hB⟩ := primeSidon p hp
  refine ⟨p^2,A,?_,hr,hB,?_⟩
  · exact hpM.trans (by nlinarith [hp.two_le])
  · rw [hA,Nat.cast_pow,Real.sqrt_sq_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (p:ℝ))]
    exact mul_le_of_le_one_left (by positivity) (by linarith)

#print axioms target_bound

end SharpBounds
