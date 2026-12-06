import ChebyshevLogCertificate
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

namespace JacobsthalFormal
open JacobsthalLean
open scoped BigOperators

def harmonicAccEval (start : ℕ) : ℕ → NIV → Option NIV
  | 0, v => some v
  | count+1, v => do
    let f ← NIV.frac 1 (start+1)
    harmonicAccEval (start+1) count (NIV.add v f)

noncomputable section

theorem encloses_harmonicAccEval {start count : ℕ} {v out : NIV}
    (hv : Encloses v (harmonic start : ℝ))
    (hev : harmonicAccEval start count v = some out) :
    Encloses out (harmonic (start + count) : ℝ) := by
  induction count generalizing start v with
  | zero =>
    simp only [harmonicAccEval, Option.some.injEq] at hev
    subst out
    simpa using hv
  | succ count ih =>
    simp only [harmonicAccEval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hev
    rcases hev with ⟨f, hf, he⟩
    have hnext : Encloses (NIV.add v f) (harmonic (start + 1) : ℝ) := by
      have h := encloses_add hv (encloses_frac hf)
      rw [harmonic_succ]
      push_cast
      simpa only [Nat.cast_add, Nat.cast_one, one_div] using h
    have h := ih hnext he
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

def eulerMidSeq (n : ℕ) : ℝ := (harmonic n : ℝ) - Real.log n - 1 / (2 * n)

end
end JacobsthalFormal
