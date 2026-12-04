import Subcubic.EulerTailSums

/-! Tail sums over arbitrary finite sets of odd integers, hence over primes. -/
namespace Subcubic
open scoped BigOperators

noncomputable def eulerPrimeOneTerm (p : ℕ) : ℝ := 2/((p:ℝ)*(p-1))
noncomputable def eulerPrimeSqrtTerm (p : ℕ) : ℝ := 2/(((p:ℝ)-1)*Real.sqrt (p:ℝ))

theorem odd_eq_two_half_add_one {p : ℕ} (hp : Odd p) : p = 2*(p/2)+1 := by
  have hm : p%2=1 := Nat.odd_iff.mp hp
  omega

theorem odd_half_injOn {s : Finset ℕ} (hs : ∀ p ∈ s, Odd p) :
    Set.InjOn (fun p : ℕ => p/2) (↑s : Set ℕ) := by
  intro p hp q hq he
  have hp' := odd_eq_two_half_add_one (hs p hp)
  have hq' := odd_eq_two_half_add_one (hs q hq)
  dsimp at he
  omega

theorem eulerPrimeOneTerm_eq_half {p : ℕ} (hp : Odd p) :
    eulerPrimeOneTerm p = eulerTailOneTerm (p/2) := by
  unfold eulerPrimeOneTerm eulerTailOneTerm
  have he : (p:ℝ) = 2*(p/2:ℕ)+1 := by exact_mod_cast odd_eq_two_half_add_one hp
  rw [he]
  ring

theorem eulerPrimeSqrtTerm_eq_half {p : ℕ} (hp : Odd p) :
    eulerPrimeSqrtTerm p = eulerTailSqrtTerm (p/2) := by
  unfold eulerPrimeSqrtTerm eulerTailSqrtTerm
  have he : (p:ℝ) = 2*(p/2:ℕ)+1 := by exact_mod_cast odd_eq_two_half_add_one hp
  rw [he]
  ring

theorem eulerPrimeOne_finite_sum_le (s : Finset ℕ)
    (hs : ∀ p ∈ s, Odd p ∧ 3722 < p) :
    (∑ p ∈ s, eulerPrimeOneTerm p) ≤ (1/3721:ℝ) := by
  have h := eulerTailOne_sum_le (s.image (fun p => p/2)) (by
    intro k hk
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hk
    have hh := (hs p hp).2
    omega)
  rw [Finset.sum_image (odd_half_injOn (fun p hp => (hs p hp).1))] at h
  convert h using 1
  apply Finset.sum_congr rfl
  exact fun p hp => eulerPrimeOneTerm_eq_half (hs p hp).1

theorem eulerPrimeSqrt_finite_sum_le (s : Finset ℕ)
    (hs : ∀ p ∈ s, Odd p ∧ 3722 < p) :
    (∑ p ∈ s, eulerPrimeSqrtTerm p) ≤ (2/61:ℝ) := by
  have h := eulerTailSqrt_sum_le (s.image (fun p => p/2)) (by
    intro k hk
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hk
    have hh := (hs p hp).2
    omega)
  rw [Finset.sum_image (odd_half_injOn (fun p hp => (hs p hp).1))] at h
  convert h using 1
  apply Finset.sum_congr rfl
  exact fun p hp => eulerPrimeSqrtTerm_eq_half (hs p hp).1

def EulerTailPrime := {p : ℕ // p.Prime ∧ 3722 < p}

theorem eulerTailPrime_odd (p : EulerTailPrime) : Odd p.val :=
  Nat.odd_iff.mpr (p.property.1.eq_two_or_odd.resolve_left (by have := p.property.2; omega))

theorem eulerPrimeOne_subtype_sum_le (s : Finset EulerTailPrime) :
    (∑ p ∈ s, eulerPrimeOneTerm p.val) ≤ (1/3721:ℝ) := by
  classical
  have h := eulerPrimeOne_finite_sum_le (s.image Subtype.val) (by
    intro p hp
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hp
    exact ⟨eulerTailPrime_odd p,p.property.2⟩)
  rwa [Finset.sum_image (fun _ _ _ _ he => Subtype.val_injective he)] at h

theorem eulerPrimeSqrt_subtype_sum_le (s : Finset EulerTailPrime) :
    (∑ p ∈ s, eulerPrimeSqrtTerm p.val) ≤ (2/61:ℝ) := by
  classical
  have h := eulerPrimeSqrt_finite_sum_le (s.image Subtype.val) (by
    intro p hp
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hp
    exact ⟨eulerTailPrime_odd p,p.property.2⟩)
  rwa [Finset.sum_image (fun _ _ _ _ he => Subtype.val_injective he)] at h

end Subcubic
