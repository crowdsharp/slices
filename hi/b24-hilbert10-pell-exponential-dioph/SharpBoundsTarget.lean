/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B24Hilbert10PellExponentialDiophBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B24Hilbert10PellExponentialDiophBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/hi/b24-hilbert10-pell-exponential-dioph/ (exclude .lake/) -/

import Mathlib.NumberTheory.Dioph
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Card

namespace SharpBounds

/-- Matiyasevich's (1970) exponential Diophantine definability of `y = x^z` over `ℕ` (`C = 1` exact). -/
def B24Hilbert10PellExponentialDiophBound (C : ℝ) : Prop :=
  C = 1 ∧
  ∃ (m : ℕ) (P : MvPolynomial (Fin (3 + m)) ℤ),
    ∀ x y z : ℕ,
      y = x ^ z ↔ ∃ w : Fin m → ℕ,
        MvPolynomial.eval
          (Fin.append (fun i : Fin 3 => match i with | 0 => (x : ℤ) | 1 => (y : ℤ) | 2 => (z : ℤ))
            (fun j => (w j : ℤ))) P = 0

private theorem realize {V : Type} {f : (V → ℕ) → ℤ} (hf : IsPoly f) :
    ∃ p : MvPolynomial V ℤ, ∀ v : V → ℕ,
      MvPolynomial.eval (fun i => (v i : ℤ)) p = f v := by
  induction hf with
  | proj i => exact ⟨MvPolynomial.X i,by simp⟩
  | const z => exact ⟨MvPolynomial.C z,by simp⟩
  | sub _ _ ih₁ ih₂ =>
    obtain ⟨p,hp⟩ := ih₁
    obtain ⟨q,hq⟩ := ih₂
    exact ⟨p-q,fun v => by simp [hp v,hq v]⟩
  | mul _ _ ih₁ ih₂ =>
    obtain ⟨p,hp⟩ := ih₁
    obtain ⟨q,hq⟩ := ih₂
    exact ⟨p*q,fun v => by simp [hp v,hq v]⟩

private def index : Option (Fin 2) → Fin 3
  | none => 1
  | some i => if i=0 then 0 else 2

private theorem power_graph : Dioph {v : Fin 3 → ℕ | v 1 = v 0 ^ v 2} := by
  have hp : Dioph.DiophFn (fun v : Fin 2 → ℕ => v 0 ^ v 1) :=
    Dioph.pow_dioph (Dioph.proj_dioph 0) (Dioph.proj_dioph 1)
  apply Dioph.ext (Dioph.reindex_dioph (Fin 3) index hp)
  intro v
  change v 0 ^ v 2 = v 1 ↔ v 1 = v 0 ^ v 2
  exact eq_comm

theorem target_bound : B24Hilbert10PellExponentialDiophBound 1 := by
  obtain ⟨V,p,hp⟩ := power_graph
  obtain ⟨P,hP⟩ := realize p.isPoly
  obtain ⟨m,f,hf,Q,hQ⟩ := P.exists_fin_right_rename
  let ix : Fin 3 ⊕ Fin m → Fin (3+m) := Sum.elim (Fin.castAdd m) (Fin.natAdd 3)
  let R := Q.rename ix
  have hconvert (v : Fin 3 → ℕ) (w : V → ℕ) :
      p (Sum.elim v w) =
      MvPolynomial.eval (Fin.append (fun i => (v i : ℤ)) (fun j => (w (f j) : ℤ))) R := by
    rw [← hP (Sum.elim v w),hQ,MvPolynomial.eval_rename]
    unfold R
    rw [MvPolynomial.eval_rename]
    apply congrArg (fun h => MvPolynomial.eval h Q)
    funext i
    cases i <;> simp [ix]
  refine ⟨rfl,m,R,?_⟩
  intro x y z
  let v (i : Fin 3) : ℕ := match i with | 0 => x | 1 => y | 2 => z
  have hv : (fun i => (v i : ℤ)) =
      (fun i : Fin 3 => match i with | 0 => (x : ℤ) | 1 => (y : ℤ) | 2 => (z : ℤ)) := by
    funext i
    fin_cases i <;> rfl
  rw [← hv]
  change v 1 = v 0 ^ v 2 ↔ _
  change (v ∈ {v : Fin 3 → ℕ | v 1 = v 0 ^ v 2}) ↔ _
  rw [hp]
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨fun j => w (f j), (hconvert v w).symm.trans hw⟩
  · rintro ⟨w,hw⟩
    let W := Function.extend f w (fun _ => (0:ℕ))
    have hW (j : Fin m) : W (f j) = w j := hf.extend_apply w _ j
    refine ⟨W, ?_⟩
    rw [hconvert v W]
    simpa only [hW] using hw

#print axioms target_bound

end SharpBounds
