import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_b78_khrapchenko_formula_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_b78_khrapchenko_formula_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-b78-khrapchenko-formula`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-b78-khrapchenko-formula/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Khrapchenko Quadratic De Morgan Formula Lower Bound: Yields tight n² formula lower bound for n-bit parity. -/
noncomputable def lemma_b78_khrapchenko_formula_spec : Prop :=
  ∀ (n : ℕ), 1 ≤ n → let A := (Finset.univ : Finset (Fin n → Bool)).filter (fun x => (Finset.univ.filter (fun i => x i = true)).card % 2 = 0); let B := (Finset.univ : Finset (Fin n → Bool)).filter (fun x => (Finset.univ.filter (fun i => x i = true)).card % 2 = 1); A.card * B.card ≤ 2 ^ (2 * n - 2)

theorem target_lemma : lemma_b78_khrapchenko_formula_spec := by
  intro n hn
  dsimp only
  classical
  let P (x : Fin n → Bool) := (Finset.univ.filter (fun i => x i = true)).card % 2 = 0
  let A := (Finset.univ : Finset (Fin n → Bool)).filter P
  let B := (Finset.univ : Finset (Fin n → Bool)).filter (fun x => ¬ P x)
  have hB : B = (Finset.univ : Finset (Fin n → Bool)).filter
      (fun x => (Finset.univ.filter (fun i => x i = true)).card % 2 = 1) := by
    ext x
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, P]
    omega
  have hcard : A.card + B.card = 2^n := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  let u := 2^(n-1)
  have he : A.card + B.card = 2 * u := by
    calc
      _ = 2 ^ n := hcard
      _ = 2 * u := by
        calc
          2 ^ n = 2 ^ ((n - 1) + 1) := congrArg (fun k : ℕ => 2^k) (by omega)
          _ = _ := by rw [pow_succ, mul_comm]
  have heR : (A.card : ℝ) + B.card = 2 * (u : ℝ) := by exact_mod_cast he
  have hR : (A.card : ℝ) * B.card ≤ (u : ℝ)^2 := by
    nlinarith only [sq_nonneg ((A.card : ℝ) - B.card), congrArg (fun x : ℝ => x^2) heR]
  have hprod : A.card * B.card ≤ u^2 := by exact_mod_cast hR
  change A.card * _ ≤ _
  rw [← hB]
  have hexp : (n - 1) * 2 = 2 * n - 2 := by omega
  simpa only [u, ← pow_mul, hexp] using hprod

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
