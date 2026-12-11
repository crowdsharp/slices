import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.FreimanK4SingleApSumsetCapBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : FreimanK4SingleApSumsetCapBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/fr/freiman-k4-single-ap-sumset-cap/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Freiman k = 4 Maximum Doubling Sumset Size Forcing Single Short-AP Containment (|A + A| ≤ C = 8 = 3·4 − 4) (`freiman-k4-single-ap-sumset-cap`):
    Exact k = 4 Freiman threshold C = 8 forcing bounded diameter a_3 <= 5 for coprime 4-sets. -/
def FreimanK4SingleApSumsetCapBound (C : ℝ) : Prop :=
  C ≤ 8 ∧
  ∀ (a₁ a₂ a₃ : ℕ),
    0 < a₁ → a₁ < a₂ → a₂ < a₃ →
    Nat.gcd a₁ (Nat.gcd a₂ a₃) = 1 →
    let A : Finset ℤ := ({0, (a₁ : ℤ), (a₂ : ℤ), (a₃ : ℤ)} : Finset ℤ)
    ((((A.product A).image (fun p => p.1 + p.2)).card : ℕ) : ℝ) ≤ C →
    a₃ ≤ 5

theorem target_bound : FreimanK4SingleApSumsetCapBound (8) := by
  refine ⟨le_rfl, ?_⟩
  intro a b c ha hab hbc hg A h
  let x : ℤ := a
  let y : ℤ := b
  let z : ℤ := c
  have hx : 0 < x := by change 0 < (a : ℤ); exact_mod_cast ha
  have hy : x < y := by change (a : ℤ) < (b : ℤ); exact_mod_cast hab
  have hz : y < z := by change (b : ℤ) < (c : ℤ); exact_mod_cast hbc
  let T := (A.product A).image (fun p => p.1 + p.2)
  have hT : T.card ≤ 8 := by exact_mod_cast h
  let B : Finset ℤ := {0,x,y,z,x+z,y+z,2*z}
  have hB : B.card = 7 := by
    dsimp only [B]
    simp (disch := (simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; omega)) only
      [Finset.card_insert_of_notMem, Finset.card_singleton]
  have hs (u v : ℤ) (hu : u ∈ A) (hv : v ∈ A) : u+v ∈ T :=
    Finset.mem_image.mpr ⟨(u,v), Finset.mk_mem_product hu hv, rfl⟩
  have h0a : (0 : ℤ) ∈ A := Finset.mem_insert_self _ _
  have hxa : x ∈ A := by simp only [A, x, Finset.mem_insert, true_or, or_true]
  have hya : y ∈ A := by simp only [A, y, Finset.mem_insert, true_or, or_true]
  have hza : z ∈ A := by simp only [A, z, Finset.mem_insert, Finset.mem_singleton, or_true]
  have hBs : B ⊆ T := by
    intro k hk
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa only [add_zero] using hs 0 0 h0a h0a
    · simpa only [zero_add] using hs 0 x h0a hxa
    · simpa only [zero_add] using hs 0 y h0a hya
    · simpa only [zero_add] using hs 0 z h0a hza
    · exact hs x z hxa hza
    · exact hs y z hya hza
    · simpa only [two_mul] using hs z z hza hza
  have hta : 2*x ∈ T := by simpa only [two_mul] using hs x x hxa hxa
  have htb : x+y ∈ T := hs x y hxa hya
  have htc : 2*y ∈ T := by simpa only [two_mul] using hs y y hya hya
  have htwo (u v : ℤ) (hu : u ∈ T) (hv : v ∈ T) (hne : u ≠ v)
      (hnu : u ∉ B) (hnv : v ∉ B) : False := by
    have hnu' : u ∉ insert v B := by simp only [Finset.mem_insert, hne, hnu, or_self, not_false_eq_true]
    have hc := Finset.card_le_card (Finset.insert_subset hu (Finset.insert_subset hv hBs))
    rw [Finset.card_insert_of_notMem hnu', Finset.card_insert_of_notMem hnv, hB] at hc
    omega
  have hcases : (2*x ∈ B ∧ x+y ∈ B) ∨ (2*x ∈ B ∧ 2*y ∈ B) ∨ (x+y ∈ B ∧ 2*y ∈ B) := by
    by_cases h₁ : 2*x ∈ B
    · by_cases h₂ : x+y ∈ B
      · exact Or.inl ⟨h₁, h₂⟩
      · by_cases h₃ : 2*y ∈ B
        · exact Or.inr (Or.inl ⟨h₁, h₃⟩)
        · exact (htwo _ _ htb htc (by omega) h₂ h₃).elim
    · by_cases h₂ : x+y ∈ B
      · by_cases h₃ : 2*y ∈ B
        · exact Or.inr (Or.inr ⟨h₂, h₃⟩)
        · exact (htwo _ _ hta htc (by omega) h₁ h₃).elim
      · exact (htwo _ _ hta htb (by omega) h₁ h₂).elim
  have hlinear : (b = 2*a ∧ c = 3*a) ∨ (b = 2*a ∧ c = 4*a) ∨ (2*b = 3*a ∧ c = 2*a) := by
    rcases hcases with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;>
      simp only [B, Finset.mem_insert, Finset.mem_singleton, x, y, z] at h₁ h₂ <;> omega
  have hunit (d : ℕ) (ha : d ∣ a) (hb : d ∣ b) (hc : d ∣ c) : d ≤ 1 := by
    have hdiv := Nat.dvd_gcd ha (Nat.dvd_gcd hb hc)
    rw [hg] at hdiv
    exact Nat.le_of_dvd (by decide) hdiv
  rcases hlinear with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨hb',hc'⟩
  · have hunit' := hunit a (dvd_refl _) ⟨2, by omega⟩ ⟨3, by omega⟩
    omega
  · have hunit' := hunit a (dvd_refl _) ⟨2, by omega⟩ ⟨4, by omega⟩
    omega
  · let d := a / 2
    have hd : a = 2*d := by dsimp only [d]; omega
    have hb'' : b = 3*d := by omega
    have hc'' : c = 4*d := by omega
    have hunit' := hunit d ⟨2, by omega⟩ ⟨3, by omega⟩ ⟨4, by omega⟩
    omega

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
