/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (Active Frontier, preferred) or v4.19.0 (Archive)
   Required Export:  SharpBounds.target_bound (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit PR to:     https://github.com/crowdsharp/slices under slices/b22-carmichael-chernick-universal/ (exclude .lake/) -/

import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Squarefree
namespace SharpBounds

/-- Airtight Mathlib-bound spec: for all `m ≥ M₀`, if `6m+1`, `12m+1`, `18m+1` are all prime,
    their product `n` is composite and satisfies Korselt's criterion (`∀ p ∣ n, p.Prime → p - 1 ∣ n - 1`). -/
def B22CarmichaelChernickUniversalBound (M₀ : ℝ) : Prop :=
  1 ≤ M₀ ∧ ∀ m : ℕ, M₀ ≤ (m : ℝ) →
    (6 * m + 1).Prime → (12 * m + 1).Prime → (18 * m + 1).Prime →
    let n := (6 * m + 1) * (12 * m + 1) * (18 * m + 1)
    ¬ n.Prime ∧ Squarefree n ∧ ∀ p : ℕ, p.Prime → p ∣ n → (p - 1) ∣ (n - 1)

end SharpBounds

theorem SharpBounds.target_bound : SharpBounds.B22CarmichaelChernickUniversalBound (1 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  intro m hm ha hb hc
  have hm1 : 1 ≤ m := by exact_mod_cast hm
  let a := 6*m+1
  let b := 12*m+1
  let c := 18*m+1
  change a.Prime at ha
  change b.Prime at hb
  change c.Prime at hc
  change ¬ (a*b*c).Prime ∧ Squarefree (a*b*c) ∧ _
  have hab : a ≠ b := by dsimp [a,b]; omega
  have hac : a ≠ c := by dsimp [a,c]; omega
  have hbc : b ≠ c := by dsimp [b,c]; omega
  have cop {x y : ℕ} (hx : x.Prime) (hy : y.Prime) (hne : x ≠ y) : x.Coprime y := by
    apply hx.coprime_iff_not_dvd.mpr
    intro hd
    exact hne ((hy.eq_one_or_self_of_dvd x hd).resolve_left hx.ne_one)
  have h1 : a*b*c = 6*m*(216*m^2+66*m+6)+1 := by dsimp [a,b,c]; ring
  have h2 : a*b*c = 12*m*(108*m^2+33*m+3)+1 := by dsimp [a,b,c]; ring
  have h3 : a*b*c = 18*m*(72*m^2+22*m+2)+1 := by dsimp [a,b,c]; ring
  refine ⟨?_, ?_, ?_⟩
  · intro hp
    have hd : a ∣ a*b*c := dvd_mul_of_dvd_left (dvd_mul_right a b) c
    have he := (hp.eq_one_or_self_of_dvd a hd).resolve_left ha.ne_one
    have hab' : a < a*b := by simpa using Nat.mul_lt_mul_of_pos_left hb.one_lt ha.pos
    have hlt := hab'.trans_le (Nat.le_mul_of_pos_right _ hc.pos)
    exact (ne_of_lt hlt) he
  · have habc : (a*b).Coprime c := Nat.coprime_mul_iff_left.mpr ⟨cop ha hc hac, cop hb hc hbc⟩
    exact (Nat.squarefree_mul habc).2 ⟨(Nat.squarefree_mul (cop ha hb hab)).2 ⟨ha.squarefree, hb.squarefree⟩, hc.squarefree⟩
  · intro p hp hd
    rcases (hp.dvd_mul.mp hd) with h | h
    · rcases (hp.dvd_mul.mp h) with h | h
      · have he := (ha.eq_one_or_self_of_dvd p h).resolve_left hp.ne_one
        rw [he, h1]
        simpa [a] using (dvd_mul_right (6*m) (216*m^2+66*m+6))
      · have he := (hb.eq_one_or_self_of_dvd p h).resolve_left hp.ne_one
        rw [he, h2]
        simpa [b] using (dvd_mul_right (12*m) (108*m^2+33*m+3))
    · have he := (hc.eq_one_or_self_of_dvd p h).resolve_left hp.ne_one
      rw [he, h3]
      simpa [c] using (dvd_mul_right (18*m) (72*m^2+22*m+2))

#print axioms SharpBounds.target_bound
