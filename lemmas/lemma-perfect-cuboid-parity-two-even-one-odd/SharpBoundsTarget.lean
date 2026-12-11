import Mathlib.Data.Nat.GCD.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_perfect_cuboid_parity_two_even_one_odd/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Primitive Perfect Cuboid Mod-4 Parity Law: In Any Primitive Euler Brick / Perfect Cuboid, Exactly ONE Edge Is Odd and TWO Edges Are Divisible by 4! (`lemma-perfect-cuboid-parity-two-even-one-odd`): Because x² ≡ 1 (mod 4) for odd x and 0 (mod 4) for even x, no two odd edges can satisfy u² + v² = d² (1 + 1 = 2 is never a square mod 4!); thus in any coprime Euler brick (a, b, c), at least two of a, b, c are even and hence exactly one is odd (forcing 4 ∣ both even edges!). -/
def lemma_perfect_cuboid_parity_two_even_one_odd_spec : Prop :=
  ∀ a b c d₁ d₂ d₃ : ℕ,
    Nat.gcd a (Nat.gcd b c) = 1 →
    a ^ 2 + b ^ 2 = d₁ ^ 2 →
    a ^ 2 + c ^ 2 = d₂ ^ 2 →
    b ^ 2 + c ^ 2 = d₃ ^ 2 →
    ((a % 2 = 1 ∧ b % 4 = 0 ∧ c % 4 = 0) ∨
     (b % 2 = 1 ∧ a % 4 = 0 ∧ c % 4 = 0) ∨
     (c % 2 = 1 ∧ a % 4 = 0 ∧ b % 4 = 0))

private theorem odd_leg_other_div4 (a b d : ℕ) (ha : a % 2 = 1)
    (h : a^2 + b^2 = d^2) : b % 4 = 0 := by
  have hfinite : ∀ x y z : Fin 8, (x.val^2 + y.val^2) % 8 = z.val^2 % 8 →
      x.val % 2 = 1 → y.val % 4 = 0 := by decide
  have hm : ((a % 8)^2 + (b % 8)^2) % 8 = (d % 8)^2 % 8 := by
    calc
      _ = (((a % 8)^2 % 8) + ((b % 8)^2 % 8)) % 8 := Nat.add_mod _ _ _
      _ = (a^2 + b^2) % 8 := by rw [← Nat.pow_mod a, ← Nat.pow_mod b, ← Nat.add_mod]
      _ = _ := by rw [h, ← Nat.pow_mod d]
  have ha' : (a % 8) % 2 = 1 := by rwa [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8)]
  have hb' := hfinite ⟨a % 8, Nat.mod_lt _ (by decide)⟩ ⟨b % 8, Nat.mod_lt _ (by decide)⟩
    ⟨d % 8, Nat.mod_lt _ (by decide)⟩ hm ha'
  rwa [show (b % 8) % 4 = b % 4 from Nat.mod_mod_of_dvd _ (by decide)] at hb'

theorem target_lemma : lemma_perfect_cuboid_parity_two_even_one_odd_spec := by
  intro a b c d₁ d₂ d₃ hg hab hac hbc
  by_cases ha : a % 2 = 1
  · exact Or.inl ⟨ha, odd_leg_other_div4 a b d₁ ha hab, odd_leg_other_div4 a c d₂ ha hac⟩
  by_cases hb : b % 2 = 1
  · exact Or.inr (Or.inl ⟨hb, odd_leg_other_div4 b a d₁ hb ((Nat.add_comm _ _).trans hab),
      odd_leg_other_div4 b c d₃ hb hbc⟩)
  by_cases hc : c % 2 = 1
  · exact Or.inr (Or.inr ⟨hc, odd_leg_other_div4 c a d₂ hc ((Nat.add_comm _ _).trans hac),
      odd_leg_other_div4 c b d₃ hc ((Nat.add_comm _ _).trans hbc)⟩)
  have hda : 2 ∣ a := Nat.dvd_of_mod_eq_zero (by omega)
  have hdb : 2 ∣ b := Nat.dvd_of_mod_eq_zero (by omega)
  have hdc : 2 ∣ c := Nat.dvd_of_mod_eq_zero (by omega)
  have hd := Nat.dvd_gcd hda (Nat.dvd_gcd hdb hdc)
  rw [hg] at hd
  exact ((by decide : ¬ (2 ∣ 1)) hd).elim

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
