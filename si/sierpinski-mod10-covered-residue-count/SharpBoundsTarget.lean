/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.SierpinskiMod10CoveredResidueCountBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : SierpinskiMod10CoveredResidueCountBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/si/sierpinski-mod10-covered-residue-count/ (exclude .lake/) -/

import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Sierpiński 5 / n Unconditionally Covered Modulo-10 Residue Classes (C / 10 Classes Closed) (`sierpinski-mod10-covered-residue-count`):
    Count C of modulo-10 residue classes universally solved for Sierpinski's 5/n = 1/x + 1/y + 1/z equation. -/
def SierpinskiMod10CoveredResidueCountBound (C : ℝ) : Prop :=
  ∃ R : Finset (Fin 10),
    C ≤ (R.card : ℝ) ∧
    ∀ r ∈ R, ∀ n : ℕ, 2 ≤ n → n % 10 = r.val →
      ∃ x y z : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧
        5 * x * y * z = n * (y * z + x * z + x * y)

private theorem egyptian (n : ℕ) (hn : 2 ≤ n) (hr : n%10 ≠ 1) :
    ∃ x y z : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧
      5*x*y*z = n*(y*z+x*z+x*y) := by
  have hmul {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ a*b := Nat.mul_le_mul ha hb
  by_cases h : n%2=0
  · let k := n/2
    have hk : 1 ≤ k := by dsimp [k]; omega
    have he : 2*k = n := by dsimp [k]; omega
    refine ⟨k,k,2*k,hk,hk,by omega,?_⟩
    nlinarith only [congrArg (fun a : ℕ => a*(5*k^2)) he]
  by_cases h0 : n%5=0
  · let k := n/5
    have hk : 1 ≤ k := by dsimp [k]; omega
    have he : 5*k=n := by dsimp [k]; omega
    refine ⟨2*k,3*k,6*k,by omega,by omega,by omega,?_⟩
    nlinarith only [congrArg (fun a : ℕ => a*(36*k^2)) he]
  by_cases h3 : n%5=3
  · let k := (n+2)/5
    have hk : 1 ≤ k := by dsimp [k]; omega
    have he : 5*k=n+2 := by dsimp [k]; omega
    refine ⟨k,k*n,k*n,hk,hmul hk (by omega),hmul hk (by omega),?_⟩
    nlinarith only [congrArg (fun a : ℕ => a*(k^2*n^2)) he]
  by_cases h4 : n%5=4
  · let k := (n+1)/5
    have hk : 1 ≤ k := by dsimp [k]; omega
    have he : 5*k=n+1 := by dsimp [k]; omega
    refine ⟨k,2*k*n,2*k*n,hk,hmul (by omega) (by omega),hmul (by omega) (by omega),?_⟩
    nlinarith only [congrArg (fun a : ℕ => a*(4*k^2*n^2)) he]
  · let k := (n+3)/10
    have h5 : n%10%5 = n%5 := Nat.mod_mod_of_dvd n (by decide)
    have h2 : n%10%2 = n%2 := Nat.mod_mod_of_dvd n (by decide)
    have h10 : n%10 < 10 := Nat.mod_lt _ (by decide)
    have hm : n%10=7 := by
      have ho : n%10%2 ≠ 0 := by rwa [h2]
      have h50 : n%10%5 ≠ 0 := by rwa [h5]
      have h53 : n%10%5 ≠ 3 := by rwa [h5]
      have h54 : n%10%5 ≠ 4 := by rwa [h5]
      generalize n%10 = r at ho h50 h53 h54 hr h10 ⊢
      interval_cases r <;> simp_all
    have he : 10*k=n+3 := by dsimp [k]; omega
    have hk : 1 ≤ k := by omega
    refine ⟨2*k,k*n,2*k*n,by omega,hmul hk (by omega),hmul (by omega) (by omega),?_⟩
    nlinarith only [congrArg (fun a : ℕ => a*(2*k^2*n^2)) he]

theorem target_bound : SierpinskiMod10CoveredResidueCountBound 9 := by
  let R := (Finset.univ : Finset (Fin 10)).erase 1
  refine ⟨R, ?_, ?_⟩
  · simp [R]
  · intro r hr n hn he
    apply egyptian n hn
    rw [he]
    intro h
    exact (Finset.mem_erase.1 hr).1 (Fin.ext h)

#print axioms target_bound

end SharpBounds
