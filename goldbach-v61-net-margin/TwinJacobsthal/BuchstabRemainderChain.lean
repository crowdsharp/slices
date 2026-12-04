import TwinJacobsthal.BuchstabCountingError

namespace TwinJacobsthal
open scoped BigOperators
variable {ι : Type*} [DecidableEq ι]

/-- Successively insert the listed indices, with a specified subweight at each step. -/
def buchstabChain : List ι → (Finset ι → ℚ) → (ι → Finset ι → ℚ) → Finset ι → ℚ
  | [], a, _ => a
  | p :: ps, a, b => buchstabChain ps (buchstabStep p a (b p)) b

def buchstabChainSupport : Finset ι → List ι → Finset ι
  | Q, [] => Q
  | Q, p :: ps => buchstabChainSupport (insert p Q) ps

/-- Each stage records the new index and the support before its insertion. -/
def buchstabStages : Finset ι → List ι → List (ι × Finset ι)
  | _, [] => []
  | Q, p :: ps => (p, Q) :: buchstabStages (insert p Q) ps

def BuchstabFresh : Finset ι → List ι → Prop
  | _, [] => True
  | Q, p :: ps => p ∉ Q ∧ BuchstabFresh (insert p Q) ps

theorem buchstabChainSupport_eq (Q : Finset ι) (ps : List ι) :
    buchstabChainSupport Q ps = Q ∪ ps.toFinset := by
  induction ps generalizing Q with
  | nil => simp [buchstabChainSupport]
  | cons p ps ih => simp [buchstabChainSupport, ih, Finset.insert_union, Finset.union_insert]

theorem buchstabFresh_of_nodup (Q : Finset ι) (ps : List ι) (hn : ps.Nodup)
    (hQ : ∀ p ∈ ps, p ∉ Q) : BuchstabFresh Q ps := by
  induction ps generalizing Q with
  | nil => trivial
  | cons p ps ih =>
    refine ⟨hQ p (by simp), ih _ hn.of_cons ?_⟩
    intro q hq hmem
    rcases Finset.mem_insert.mp hmem with h | h
    · exact (List.nodup_cons.mp hn).1 (h ▸ hq)
    · exact hQ q (by simp [hq]) h

theorem buchstabChain_empty_coefficient (ps : List ι) (a : Finset ι → ℚ)
    (b : ι → Finset ι → ℚ) : buchstabChain ps a b ∅ = a ∅ := by
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih => simp [buchstabChain, ih, buchstabStep]

/-- The root budget is refined, but every subbranch must retain its empty term. -/
theorem nontrivialSieveRemainder_buchstabChain (Q : Finset ι) (ps : List ι)
    (hf : BuchstabFresh Q ps) (a : Finset ι → ℚ) (b : ι → Finset ι → ℚ) (w : ι → ℚ) :
    nontrivialSieveRemainder (buchstabChainSupport Q ps) (buchstabChain ps a b) w =
      nontrivialSieveRemainder Q a w +
        ((buchstabStages Q ps).map (fun t => w t.1 * sieveRemainder t.2 (b t.1) w)).sum := by
  induction ps generalizing Q a with
  | nil => simp [buchstabChainSupport, buchstabChain, buchstabStages]
  | cons p ps ih =>
    rw [buchstabChainSupport, buchstabChain, ih _ hf.2,
      nontrivialSieveRemainder_buchstabStep Q p hf.1]
    simp [buchstabStages, add_assoc]

theorem sieveRemainder_buchstabChain (Q : Finset ι) (ps : List ι)
    (hf : BuchstabFresh Q ps) (a : Finset ι → ℚ) (b : ι → Finset ι → ℚ) (w : ι → ℚ) :
    sieveRemainder (buchstabChainSupport Q ps) (buchstabChain ps a b) w =
      sieveRemainder Q a w +
        ((buchstabStages Q ps).map (fun t => w t.1 * sieveRemainder t.2 (b t.1) w)).sum := by
  rw [sieveRemainder_eq_nontrivial, nontrivialSieveRemainder_buchstabChain Q ps hf,
    buchstabChain_empty_coefficient, sieveRemainder_eq_nontrivial]
  ring

theorem sieveMain_buchstabChain (Q : Finset ι) (ps : List ι)
    (hf : BuchstabFresh Q ps) (a : Finset ι → ℚ) (b : ι → Finset ι → ℚ) (g : ι → ℚ) :
    sieveMain (buchstabChainSupport Q ps) (buchstabChain ps a b) g =
      sieveMain Q a g -
        ((buchstabStages Q ps).map (fun t => g t.1 * sieveMain t.2 (b t.1) g)).sum := by
  induction ps generalizing Q a with
  | nil => simp [buchstabChainSupport, buchstabChain, buchstabStages]
  | cons p ps ih =>
    rw [buchstabChainSupport, buchstabChain, ih _ hf.2, sieveMain_buchstabStep Q p hf.1]
    simp [buchstabStages]
    ring

theorem buchstabChain_lower (Q : Finset ι) (ps : List ι) (hf : BuchstabFresh Q ps)
    (a : Finset ι → ℚ) (b : ι → Finset ι → ℚ) (ha : SieveLower Q a)
    (hb : ∀ t ∈ buchstabStages Q ps, SieveUpper t.2 (b t.1)) :
    SieveLower (buchstabChainSupport Q ps) (buchstabChain ps a b) := by
  induction ps generalizing Q a with
  | nil => exact ha
  | cons p ps ih =>
    apply ih _ hf.2 _ (buchstabStep_lower Q p hf.1 a (b p) ha (hb (p,Q) (by simp [buchstabStages])))
    intro t ht
    exact hb t (by simp [buchstabStages, ht])

theorem buchstabChain_upper (Q : Finset ι) (ps : List ι) (hf : BuchstabFresh Q ps)
    (a : Finset ι → ℚ) (b : ι → Finset ι → ℚ) (ha : SieveUpper Q a)
    (hb : ∀ t ∈ buchstabStages Q ps, SieveLower t.2 (b t.1)) :
    SieveUpper (buchstabChainSupport Q ps) (buchstabChain ps a b) := by
  induction ps generalizing Q a with
  | nil => exact ha
  | cons p ps ih =>
    apply ih _ hf.2 _ (buchstabStep_upper Q p hf.1 a (b p) ha (hb (p,Q) (by simp [buchstabStages])))
    intro t ht
    exact hb t (by simp [buchstabStages, ht])

end TwinJacobsthal
