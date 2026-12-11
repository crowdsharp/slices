/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-farey-mediant-unimodular-irreducibility`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-farey-mediant-unimodular-irreducibility/ (exclude .lake/) -/

import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Specification — Farey Sequence Neighbor Unimodularity & Mediant Irreducibility (b c − a d = 1 ⟹ gcd(a + c, b + d) = 1) (`summit-farey-mediant-unimodular-irreducibility`):
    Whenever a/b < c/d are unimodular Farey neighbors (b c − a d = 1), their Stern–Brocot mediant (a + c)/(b + d) lies strictly between them, satisfies BOTH unimodular equations b(a + c) − a(b + d) = 1 and (b + d)c − (a + c)d = 1, and is ALREADY in lowest terms!
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-farey-mediant-unimodular-irreducibility/`. -/
def target_conjecture : Prop :=
  ∀ (a b c d : ℕ), 1 ≤ b → 1 ≤ d →
    (b : ℤ) * (c : ℤ) - (a : ℤ) * (d : ℤ) = 1 →
    ((b : ℤ) * ((a + c : ℕ) : ℤ) - (a : ℤ) * ((b + d : ℕ) : ℤ) = 1) ∧
    (((b + d : ℕ) : ℤ) * (c : ℤ) - ((a + c : ℕ) : ℤ) * (d : ℤ) = 1) ∧
    Nat.Coprime (a + c) (b + d)

theorem target_theorem : target_conjecture := by
  intro a b c d hb hd h
  have h₁ : (b : ℤ)*((a+c:ℕ):ℤ) - (a:ℤ)*((b+d:ℕ):ℤ) = 1 := by
    push_cast
    calc
      _ = (b:ℤ)*c - (a:ℤ)*d := by ring
      _ = 1 := h
  have h₂ : ((b+d:ℕ):ℤ)*(c:ℤ) - ((a+c:ℕ):ℤ)*(d:ℤ) = 1 := by
    push_cast
    calc
      _ = (b:ℤ)*c - (a:ℤ)*d := by ring
      _ = 1 := h
  refine ⟨h₁,h₂,?_⟩
  let g := Nat.gcd (a+c) (b+d)
  have hg₁ : (g:ℤ) ∣ ((a+c:ℕ):ℤ) := by exact_mod_cast Nat.gcd_dvd_left (a+c) (b+d)
  have hg₂ : (g:ℤ) ∣ ((b+d:ℕ):ℤ) := by exact_mod_cast Nat.gcd_dvd_right (a+c) (b+d)
  have hdiv : (g:ℤ) ∣ (1:ℤ) := by
    rw [← h₁]
    exact Int.dvd_sub (dvd_mul_of_dvd_right hg₁ _) (dvd_mul_of_dvd_right hg₂ _)
  exact Nat.dvd_one.mp (by exact_mod_cast hdiv : g ∣ 1)

#print axioms target_theorem

end SharpBounds
