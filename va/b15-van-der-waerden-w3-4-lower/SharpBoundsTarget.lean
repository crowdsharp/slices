import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
namespace SharpBounds

/-- Airtight Mathlib-bound spec: Van der Waerden number `W(3, 4) ≥ N`: there exists a 3-coloring
    of `{1, ..., ⌊N⌋ - 1}` with no monochromatic 4-term arithmetic progression (known `W(3, 4) ≥ 293`). -/
def B15VanDerWaerdenW34LowerBound (N : ℝ) : Prop :=
  ∃ c : ℕ → Fin 3, ∀ a d : ℕ, 1 ≤ a → 1 ≤ d → ((a + 3 * d : ℕ) : ℝ) < N →
    ¬ (c a = c (a + d) ∧ c a = c (a + 2 * d) ∧ c a = c (a + 3 * d))

end SharpBounds
namespace SharpBounds
private def bits0 : ℕ := 0x181107434c04e72032c2e0881c0883a1a6027390196170440e0441d0d30139c80cb0b82204
private def bits1 : ℕ := 0x6a09010a1db00db850809056350480850ed806dc2840482b1a824042876c036e14202415a
private def bits2 : ℕ := 0x14e68ac122018044835167280a7345609100c02241a8b3940539a2b04880601120d459ca0
private def mask (t : Fin 3) : ℕ := if t = 0 then bits0 else if t = 1 then bits1 else bits2
private def color (n : ℕ) : Fin 3 := if bits0.testBit n then 0 else if bits1.testBit n then 1 else 2
private theorem chosen {n : ℕ} (hn : 1 ≤ n) (hN : n < 293) : (mask (color n)).testBit n = true := by
  have hcover : (1 ||| bits0 ||| bits1 ||| bits2 : ℕ) = 2^293-1 := by decide
  have hc := congrArg (fun m : ℕ => m.testBit n) hcover
  have ho : (1:ℕ).testBit n = false := by
    cases h : (1:ℕ).testBit n with
    | false => rfl
    | true => exact False.elim (by have := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h; omega)
  simp only [Nat.testBit_or,Nat.testBit_two_pow_sub_one,hN,decide_true,ho,Bool.false_or] at hc
  unfold color mask
  by_cases h0 : bits0.testBit n = true <;> by_cases h1 : bits1.testBit n = true <;> simp_all
private def hits (m d : ℕ) : ℕ := m &&& (m >>> (1*d)) &&& (m >>> (2*d)) &&& (m >>> (3*d))
private theorem noHits (t : Fin 3) (d : ℕ) (hd : 1 ≤ d) (hh : d ≤ 97) : hits (mask t) d = 0 := by
  have table (t : Fin 3) : (List.range 97).all (fun i => hits (mask t) (i+1) == 0) = true := by
    fin_cases t <;> decide
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have h := List.all_eq_true.mp (table t) q (List.mem_range.mpr (by omega))
  exact eq_of_beq h

theorem target_bound : B15VanDerWaerdenW34LowerBound 293 := by
  refine ⟨color, ?_⟩
  intro a d ha hd hN hm
  have hN' : a + 3*d < 293 := by exact_mod_cast hN
  let t := color a
  have h0 : (mask t).testBit a = true := chosen ha (by omega)
  have e1 : color (a+1*d) = t := by simpa [t] using hm.1.symm
  have h1 : (mask t).testBit (1*d+a) = true := by
    rw [Nat.add_comm, ← e1]
    exact chosen (by omega) (by omega)
  have e2 : color (a+2*d) = t := by simpa [t] using hm.2.1.symm
  have h2 : (mask t).testBit (2*d+a) = true := by
    rw [Nat.add_comm, ← e2]
    exact chosen (by omega) (by omega)
  have e3 : color (a+3*d) = t := by simpa [t] using hm.2.2.symm
  have h3 : (mask t).testBit (3*d+a) = true := by
    rw [Nat.add_comm, ← e3]
    exact chosen (by omega) (by omega)
  have hz := congrArg (fun m : ℕ => m.testBit a) (noHits t d hd (by omega))
  simp only [hits,Nat.testBit_and,Nat.testBit_shiftRight,Nat.zero_testBit,h0,h1,h2,h3,Bool.and_self] at hz
  contradiction
end SharpBounds
#print axioms SharpBounds.target_bound
