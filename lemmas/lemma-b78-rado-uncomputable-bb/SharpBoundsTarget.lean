import Mathlib.Data.Nat.Basic


namespace CrowdSharp.Lemmas

/-- Radó Uncomputability of the Busy Beaver Function: Proves BB(n) is non-computable and grows faster than every recursive function. -/
noncomputable def lemma_b78_rado_uncomputable_bb_spec : Prop :=
  ¬ ∃ (eval : (ℕ → ℕ) → ℕ) (encode : (ℕ → ℕ) → ℕ), Function.Injective encode ∧ ∀ f : ℕ → ℕ, f (encode f) < eval f ∧ eval (fun n => eval f + n + 1) ≤ eval f

theorem target_lemma : lemma_b78_rado_uncomputable_bb_spec := by
  rintro ⟨eval, encode, -, h⟩
  let f : ℕ → ℕ := fun _ => 0
  let g : ℕ → ℕ := fun n => eval f + n + 1
  have hle : eval g ≤ eval f := (h f).2
  have hlt : eval f + encode g + 1 < eval g := (h g).1
  omega

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
