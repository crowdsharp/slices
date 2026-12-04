import TwinJacobsthal.MillsNestedIntervals

namespace TwinJacobsthal
noncomputable section

/-- A path through chosen successor pairs. The bits are indexed from zero. -/
def millsBranchPath (next : ℕ → Bool → ℕ) (seed : ℕ) (bits : ℕ → Bool) : ℕ → ℕ
  | 0 => seed
  | n + 1 => next (millsBranchPath next seed bits n) (bits n)

theorem millsBranchPath_ge {next : ℕ → Bool → ℕ} {seed N : ℕ} (hseed : N ≤ seed)
    (hnext : ∀ a, N ≤ a → ∀ b, N ≤ next a b) (bits : ℕ → Bool) (n : ℕ) :
    N ≤ millsBranchPath next seed bits n := by
  induction n with
  | zero => exact hseed
  | succ n ih => exact hnext _ ih _

theorem millsBranchPath_property {P : ℕ → Prop} {next : ℕ → Bool → ℕ} {seed N : ℕ}
    (hseed : N ≤ seed) (hp : P seed)
    (hnext : ∀ a, N ≤ a → ∀ b, N ≤ next a b ∧ P (next a b))
    (bits : ℕ → Bool) (n : ℕ) : P (millsBranchPath next seed bits n) := by
  cases n with
  | zero => exact hp
  | succ n =>
    exact (hnext _ (millsBranchPath_ge hseed (fun a ha b => (hnext a ha b).1) bits n) _).2

theorem millsBranchPath_injective {next : ℕ → Bool → ℕ} {seed N : ℕ}
    (hseed : N ≤ seed) (hnext : ∀ a, N ≤ a → ∀ b, N ≤ next a b)
    (hinj : ∀ a, N ≤ a → Function.Injective (next a)) :
    Function.Injective (millsBranchPath next seed) := by
  intro u v huv
  funext n
  have hn := congrFun huv n
  have hs := congrFun huv (n + 1)
  change next (millsBranchPath next seed u n) (u n) =
    next (millsBranchPath next seed v n) (v n) at hs
  rw [← hn] at hs
  exact hinj _ (millsBranchPath_ge hseed hnext u n) hs

/-- Cantor's diagonal argument, recorded explicitly for the branch space. -/
theorem mills_boolean_sequences_uncountable : Uncountable (ℕ → Bool) := by
  apply uncountable_iff_forall_not_surjective.mpr
  intro f hf
  obtain ⟨n, hn⟩ := hf (fun k => !(f k k))
  have hh := congrFun hn n
  cases he : f n n <;> simp_all

/-- A binary successor rule with strict power-interval containment supplies
uncountably many constants, with the first required digit at exponent `β`. -/
theorem mills_constants_uncountable_of_successors {β : ℝ} (hβ : 0 < β)
    {P : ℕ → Prop} {next : ℕ → Bool → ℕ} {seed N : ℕ}
    (hseed : N ≤ seed) (hseed2 : 2 ≤ seed) (hp : P seed)
    (hnext : ∀ a, N ≤ a → ∀ b, N ≤ next a b ∧ P (next a b) ∧
      (a : ℝ) ^ β < (next a b : ℝ) ∧ (next a b : ℝ) + 1 < ((a : ℝ) + 1) ^ β)
    (hinj : ∀ a, N ≤ a → Function.Injective (next a)) :
    ¬ {θ : ℝ | 1 < θ ∧ ∀ m : ℕ, 1 ≤ m → P ⌊θ ^ (β ^ m)⌋₊}.Countable := by
  let path := millsBranchPath next seed
  have hge (u : ℕ → Bool) (n : ℕ) : N ≤ path u n :=
    millsBranchPath_ge hseed (fun a ha b => (hnext a ha b).1) u n
  have hl (u : ℕ → Bool) (n : ℕ) : (path u n : ℝ) ^ β < (path u (n + 1) : ℝ) :=
    (hnext _ (hge u n) (u n)).2.2.1
  have hu (u : ℕ → Bool) (n : ℕ) :
      (path u (n + 1) : ℝ) + 1 < ((path u n : ℝ) + 1) ^ β :=
    (hnext _ (hge u n) (u n)).2.2.2
  let f : (ℕ → Bool) → ℝ := fun u => millsRootLimit β (path u)
  have hfloor (u : ℕ → Bool) (n : ℕ) : ⌊f u ^ (β ^ (n + 1))⌋₊ = path u n :=
    millsRootLimit_floor hβ hseed2 (hl u) (hu u) n
  have hfinj : Function.Injective f := by
    intro u v he
    apply millsBranchPath_injective hseed (fun a ha b => (hnext a ha b).1) hinj
    funext n
    change path u n = path v n
    rw [← hfloor u n, ← hfloor v n, he]
  have hmem (u : ℕ → Bool) : 1 < f u ∧
      ∀ m : ℕ, 1 ≤ m → P ⌊f u ^ (β ^ m)⌋₊ := by
    refine ⟨millsRootLimit_gt_one hβ hseed2 (hl u) (hu u), ?_⟩
    intro m hm
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [hfloor]
    exact millsBranchPath_property hseed hp
      (fun a ha b => ⟨(hnext a ha b).1, (hnext a ha b).2.1⟩) u n
  intro hc
  have hi := hc.preimage hfinj
  have he : f ⁻¹' {θ : ℝ | 1 < θ ∧ ∀ m : ℕ, 1 ≤ m → P ⌊θ ^ (β ^ m)⌋₊} = Set.univ := by
    ext u
    simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_univ, iff_true]
    exact hmem u
  rw [he] at hi
  letI : Uncountable (ℕ → Bool) := mills_boolean_sequences_uncountable
  exact Set.not_countable_univ hi

/-- Two suitable integers above every sufficiently large input are enough;
the successor choices are constructed here, not supplied as an extra premise. -/
theorem mills_constants_uncountable_of_two_choices {β : ℝ} (hβ : 1 < β)
    {P : ℕ → Prop} {N : ℕ} (hN : 2 ≤ N)
    (hbranch : ∀ a, N ≤ a → ∃ b₀ b₁ : ℕ, b₀ ≠ b₁ ∧
      (P b₀ ∧ (a : ℝ) ^ β < (b₀ : ℝ) ∧ (b₀ : ℝ) + 1 < ((a : ℝ) + 1) ^ β) ∧
      (P b₁ ∧ (a : ℝ) ^ β < (b₁ : ℝ) ∧ (b₁ : ℝ) + 1 < ((a : ℝ) + 1) ^ β)) :
    ¬ {θ : ℝ | 1 < θ ∧ ∀ m : ℕ, 1 ≤ m → P ⌊θ ^ (β ^ m)⌋₊}.Countable := by
  classical
  have hchoice (a : ℕ) (ha : N ≤ a) : ∃ f : Bool → ℕ, Function.Injective f ∧
      ∀ b, N ≤ f b ∧ P (f b) ∧ (a : ℝ) ^ β < (f b : ℝ) ∧
        (f b : ℝ) + 1 < ((a : ℝ) + 1) ^ β := by
    obtain ⟨b₀, b₁, hne, h₀, h₁⟩ := hbranch a ha
    have hlarge (b : ℕ) (hb : (a : ℝ) ^ β < (b : ℝ)) : N ≤ b := by
      have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
      have hab : a < b := by
        exact_mod_cast (Real.self_le_rpow_of_one_le ha1 hβ.le).trans_lt hb
      omega
    refine ⟨(fun b => if b then b₁ else b₀), ?_, ?_⟩
    · intro u v huv
      cases u <;> cases v <;> simp_all
    · intro b
      cases b
      · exact ⟨hlarge b₀ h₀.2.1, h₀⟩
      · exact ⟨hlarge b₁ h₁.2.1, h₁⟩
  choose step hstepinj hstepspec using hchoice
  let next : ℕ → Bool → ℕ := fun a b => if ha : N ≤ a then step a ha b else N
  have hs (a : ℕ) (ha : N ≤ a) (b : Bool) : N ≤ next a b ∧ P (next a b) ∧
      (a : ℝ) ^ β < (next a b : ℝ) ∧ (next a b : ℝ) + 1 < ((a : ℝ) + 1) ^ β := by
    simpa only [next, dif_pos ha] using hstepspec a ha b
  have hi (a : ℕ) (ha : N ≤ a) : Function.Injective (next a) := by
    simpa only [next, dif_pos ha] using hstepinj a ha
  exact mills_constants_uncountable_of_successors (by linarith) (hs N le_rfl false).1
    (hN.trans (hs N le_rfl false).1) (hs N le_rfl false).2.1 hs hi

end
end TwinJacobsthal
