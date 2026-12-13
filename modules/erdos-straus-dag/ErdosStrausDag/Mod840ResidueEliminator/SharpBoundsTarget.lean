import ErdosStrausDag.Specs
import Mathlib.Tactic.Ring

open ErdosStrausDag.Specs

namespace ErdosStrausDag.Mod840ResidueEliminator

private theorem non_special_has_solution (n : ℕ) (hn : 2 ≤ n) (hs : n % 12 ≠ 1) :
    HasErdosStraus n := by
  by_cases hEven : n % 2 = 0
  · have he : n = 2 * (n / 2) := by omega
    have ha : 1 ≤ n / 2 := by omega
    refine ⟨n / 2, n, n, ha, by omega, by omega, ?_⟩
    have h (a : ℕ) : 4 * a * (2 * a) * (2 * a) =
        (2 * a) * (a * (2 * a) + a * (2 * a) + (2 * a) * (2 * a)) := by ring
    let a := n / 2
    change 4 * a * n * n = n * (a * n + a * n + n * n)
    change n = 2 * a at he
    rw [he]
    exact h a
  by_cases hThree : n % 3 = 0
  · have he : n = 3 * (n / 3) := by omega
    have ha : 1 ≤ n / 3 := by omega
    refine ⟨n / 3, 2 * n, 2 * n, ha, by omega, by omega, ?_⟩
    let a := n / 3
    change 4 * a * (2 * n) * (2 * n) =
      n * (a * (2 * n) + a * (2 * n) + (2 * n) * (2 * n))
    change n = 3 * a at he
    rw [he]
    ring
  by_cases hTwo : n % 3 = 2
  · let a := (n + 1) / 3
    have ha : 1 ≤ a := by dsimp [a]; omega
    have hcoeff : 4 * a = 1 + a + n := by dsimp [a]; omega
    refine ⟨a, n, n * a, ha, by omega, Nat.mul_pos (by omega) ha, ?_⟩
    calc
      _ = a * n ^ 2 * (4 * a) := by ring
      _ = a * n ^ 2 * (1 + a + n) := by rw [hcoeff]
      _ = _ := by ring
  · have hFour : n % 4 = 3 := by omega
    let a := (n + 1) / 4
    have ha : 1 ≤ a := by dsimp [a]; omega
    have hcoeff : 4 * a = n + 1 := by dsimp [a]; omega
    have hnA : 1 ≤ 2 * n * a := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) ha
    refine ⟨a, 2 * n * a, 2 * n * a, ha, hnA, hnA, ?_⟩
    calc
      _ = 4 * n ^ 2 * a ^ 2 * (4 * a) := by ring
      _ = 4 * n ^ 2 * a ^ 2 * (n + 1) := by rw [hcoeff]
      _ = _ := by ring

private theorem five_mod_eight (n : ℕ) (hn : 2 ≤ n) (hr : n % 8 = 5) :
    HasErdosStraus n := by
  let a := (n + 3) / 8
  have ha : 1 ≤ a := by dsimp [a]; omega
  have he : 8 * a = n + 3 := by dsimp [a]; omega
  have hpa : 1 ≤ n * a := Nat.mul_pos (by omega) ha
  refine ⟨2 * a, n * a, 2 * (n * a), Nat.mul_pos (by decide) ha, hpa,
    Nat.mul_pos (by decide) hpa, ?_⟩
  calc
    _ = 2 * n ^ 2 * a ^ 2 * (8 * a) := by ring
    _ = 2 * n ^ 2 * a ^ 2 * (n + 3) := by rw [he]
    _ = _ := by ring

/-- The two remaining unit fractions use denominators u*q and v*n*q,
where d*q = v*n+u. The constants verify the resulting identity. -/
private theorem factored_solution (n m u v d : ℕ)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hcoeff : 4 * m * u * v = m * d + u * v)
    (hdvd : d ∣ v * n + u) : HasErdosStraus n := by
  obtain ⟨q, hq⟩ := hdvd
  have hqpos : 1 ≤ q := by
    by_contra! h
    have hz : q = 0 := by omega
    simp only [hz, Nat.mul_zero] at hq
    omega
  refine ⟨m * n, u * q, v * n * q, Nat.mul_pos hm hn, Nat.mul_pos hu hqpos,
    Nat.mul_pos (Nat.mul_pos hv hn) hqpos, ?_⟩
  calc
    _ = (4 * m * u * v) * (n ^ 2 * q ^ 2) := by ring
    _ = (m * d + u * v) * (n ^ 2 * q ^ 2) := by rw [hcoeff]
    _ = m * (d * q) * (n ^ 2 * q) + u * v * (n ^ 2 * q ^ 2) := by ring
    _ = m * (v * n + u) * (n ^ 2 * q) + u * v * (n ^ 2 * q ^ 2) := by rw [← hq]
    _ = _ := by ring

private def covered (r : ℕ) : Prop :=
  r % 12 ≠ 1 ∨ r % 8 = 5 ∨ r % 15 = 7 ∨ r % 15 = 13 ∨
  r % 7 = 3 ∨ r % 7 = 5 ∨ r % 7 = 6 ∨ r % 5 = 0 ∨ r % 7 = 0 ∨
  r = 1 ∨ r = 121 ∨ r = 169 ∨ r = 289 ∨ r = 361 ∨ r = 529

private instance (r : ℕ) : Decidable (covered r) := by
  unfold covered
  infer_instance

private def checkResidues : ℕ → Bool
  | 0 => true
  | r + 1 => decide (covered r) && checkResidues r

private theorem checkResidues_sound (n r : ℕ) (h : checkResidues n = true) (hr : r < n) :
    covered r := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [checkResidues, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases heq : r = n
    · simpa only [heq] using h.1
    · exact ih h.2 (by omega)

set_option maxRecDepth 12000 in
private theorem covered_all : checkResidues 840 = true := rfl

theorem mod840_residue_eliminator_ok : Mod840ResidueEliminatorSpec := by
  intro p hp hnothard
  have h₁₂ := Nat.mod_mod_of_dvd p (by decide : 12 ∣ 840)
  have h₈ := Nat.mod_mod_of_dvd p (by decide : 8 ∣ 840)
  have h₁₅ := Nat.mod_mod_of_dvd p (by decide : 15 ∣ 840)
  have h₇ := Nat.mod_mod_of_dvd p (by decide : 7 ∣ 840)
  have h₅ := Nat.mod_mod_of_dvd p (by decide : 5 ∣ 840)
  have h := checkResidues_sound 840 (p % 840) covered_all (Nat.mod_lt p (by decide))
  unfold covered at h
  rw [h₁₂, h₈, h₁₅, h₇, h₅] at h
  rcases h with h | h | h | h | h | h | h | h | h | h
  · exact non_special_has_solution p hp.two_le h
  · exact five_mod_eight p hp.two_le h
  · exact factored_solution p 4 2 4 30 hp.one_le (by decide) (by decide) (by decide)
      (by decide) (by omega)
  · exact factored_solution p 4 4 2 30 hp.one_le (by decide) (by decide) (by decide)
      (by decide) (by omega)
  · exact factored_solution p 2 1 2 7 hp.one_le (by decide) (by decide) (by decide)
      (by decide) (by omega)
  · exact factored_solution p 2 2 1 7 hp.one_le (by decide) (by decide) (by decide)
      (by decide) (by omega)
  · exact factored_solution p 2 2 2 14 hp.one_le (by decide) (by decide) (by decide)
      (by decide) (by omega)
  · have hp5 : p = 5 := by
      have hd : 5 ∣ p := Nat.dvd_of_mod_eq_zero h
      rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
    subst p
    exact ⟨2, 4, 20, by decide, by decide, by decide, rfl⟩
  · have hp7 : p = 7 := by
      have hd : 7 ∣ p := Nat.dvd_of_mod_eq_zero h
      rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
    subst p
    exact ⟨2, 28, 28, by decide, by decide, by decide, rfl⟩
  · exact (hnothard (by simpa [isMordellHardResidue840] using h)).elim

#print axioms mod840_residue_eliminator_ok

end ErdosStrausDag.Mod840ResidueEliminator
