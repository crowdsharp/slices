import LovaszVtHamiltonianDag.Specs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Combinatorics.Colex
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Relation
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Find














namespace LovaszVtHamiltonianDag.FiveOrbit

abbrev V := Fin 5 ⊕ Fin 5

private def inside (a : ℕ) (d : Fin 5) : Bool :=
  if d = 0 then false else if d = 1 ∨ d = 4 then a.testBit 0 else a.testBit 1

def model (a b c : ℕ) : V → V → Bool
  | .inl i, .inl j => inside a (j - i)
  | .inr i, .inr j => inside b (j - i)
  | .inl i, .inr j => c.testBit (j - i).val
  | .inr i, .inl j => c.testBit (i - j).val

private def degree (G : V → V → Bool) (x : V) : ℕ :=
  (Finset.univ.filter (fun y => G x y = true)).card

private def certificate : ℕ → ℕ
  | 7 => 7294618350
  | 11 => 8361947250
  | 13 => 9183647250
  | 14 => 9281745360
  | 19 => 9483726150
  | 21 => 9483726150
  | 22 => 9371548260
  | 25 => 9483726150
  | 26 => 8473915260
  | 28 => 9264815370
  | 161 => 8765943210
  | 162 => 9876543210
  | 164 => 7895643210
  | 168 => 8956743210
  | 176 => 9567843210
  | 193 => 7586943210
  | 194 => 8697543210
  | 196 => 9758643210
  | 200 => 9685743210
  | 208 => 6975843210
  | 289 => 9567831420
  | 290 => 8765931420
  | 292 => 9876531420
  | 296 => 7895631420
  | 304 => 8956731420
  | 321 => 6975831420
  | 322 => 7586931420
  | 324 => 8697531420
  | 328 => 9758631420
  | 336 => 9685731420
  | _ => 0

private def path (a b c : ℕ) (i : Fin 10) : Fin 10 :=
  ⟨(certificate (a * 128 + b * 32 + c) / 10 ^ i.val) % 10, Nat.mod_lt _ (by decide)⟩

private def valid (a b c : ℕ) : Bool :=
  decide (degree (model a b c) (.inl 0) = 3 ∧ degree (model a b c) (.inr 0) = 3 ∧ c ≠ 0)

private def goodPath (a b c : ℕ) : Prop :=
  (∀ i j, path a b c i = path a b c j → i = j) ∧
    ∀ i j : Fin 10, i.val + 1 = j.val →
      model a b c (finSumFinEquiv.symm (path a b c i)) (finSumFinEquiv.symm (path a b c j)) = true

private def checked (a b c : ℕ) : Bool :=
  !valid a b c || decide
    ((∀ i j, path a b c i = path a b c j → i = j) ∧
      ∀ i j : Fin 10, i.val + 1 = j.val →
        model a b c (finSumFinEquiv.symm (path a b c i)) (finSumFinEquiv.symm (path a b c j)) = true)

private theorem block_0_0 (c : Fin 32) : checked 0 0 c.val = true := by
  fin_cases c <;> rfl

private theorem block_0_1 (c : Fin 32) : checked 0 1 c.val = true := by
  fin_cases c <;> rfl

private theorem block_0_2 (c : Fin 32) : checked 0 2 c.val = true := by
  fin_cases c <;> rfl

private theorem block_0_3 (c : Fin 32) : checked 0 3 c.val = true := by
  fin_cases c <;> rfl

private theorem block_1_0 (c : Fin 32) : checked 1 0 c.val = true := by
  fin_cases c <;> rfl

private theorem block_1_1 (c : Fin 32) : checked 1 1 c.val = true := by
  fin_cases c <;> rfl

private theorem block_1_2 (c : Fin 32) : checked 1 2 c.val = true := by
  fin_cases c <;> rfl

private theorem block_1_3 (c : Fin 32) : checked 1 3 c.val = true := by
  fin_cases c <;> rfl

private theorem block_2_0 (c : Fin 32) : checked 2 0 c.val = true := by
  fin_cases c <;> rfl

private theorem block_2_1 (c : Fin 32) : checked 2 1 c.val = true := by
  fin_cases c <;> rfl

private theorem block_2_2 (c : Fin 32) : checked 2 2 c.val = true := by
  fin_cases c <;> rfl

private theorem block_2_3 (c : Fin 32) : checked 2 3 c.val = true := by
  fin_cases c <;> rfl

private theorem block_3_0 (c : Fin 32) : checked 3 0 c.val = true := by
  fin_cases c <;> rfl

private theorem block_3_1 (c : Fin 32) : checked 3 1 c.val = true := by
  fin_cases c <;> rfl

private theorem block_3_2 (c : Fin 32) : checked 3 2 c.val = true := by
  fin_cases c <;> rfl

private theorem block_3_3 (c : Fin 32) : checked 3 3 c.val = true := by
  fin_cases c <;> rfl

private theorem all_checked (a b : Fin 4) (c : Fin 32) :
    checked a.val b.val c.val = true := by
  fin_cases a <;> fin_cases b
  · exact block_0_0 c
  · exact block_0_1 c
  · exact block_0_2 c
  · exact block_0_3 c
  · exact block_1_0 c
  · exact block_1_1 c
  · exact block_1_2 c
  · exact block_1_3 c
  · exact block_2_0 c
  · exact block_2_1 c
  · exact block_2_2 c
  · exact block_2_3 c
  · exact block_3_0 c
  · exact block_3_1 c
  · exact block_3_2 c
  · exact block_3_3 c

theorem model_path (a b : Fin 4) (c : Fin 32)
    (h₀ : degree (model a.val b.val c.val) (.inl 0) = 3)
    (h₁ : degree (model a.val b.val c.val) (.inr 0) = 3) (hc : c.val ≠ 0) :
    ∃ P : Fin 10 ≃ V, ∀ i j : Fin 10, i.val + 1 = j.val →
      model a.val b.val c.val (P i) (P j) = true := by
  have hv : valid a.val b.val c.val = true := decide_eq_true ⟨h₀,h₁,hc⟩
  have H := all_checked a b c
  unfold checked at H
  rw [hv] at H
  have hgood : goodPath a.val b.val c.val := by
    unfold goodPath
    exact of_decide_eq_true H
  obtain ⟨hA,hP⟩ := hgood
  let q := Equiv.ofBijective (path a.val b.val c.val)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hA, rfl⟩)
  exact ⟨q.trans (finSumFinEquiv (m := 5) (n := 5)).symm, hP⟩

end LovaszVtHamiltonianDag.FiveOrbit








namespace LovaszVtHamiltonianDag.FiveOrbit



def shift (k : Fin 5) : V → V
  | .inl i => .inl (i + k)
  | .inr i => .inr (i + k)

private def preserving (adj : Fin 10 → Fin 10 → Bool) : Subgroup (Equiv.Perm (Fin 10)) where
  carrier := {σ | ∀ a b, adj a b = adj (σ a) (σ b)}
  one_mem' := by simp
  mul_mem' := by
    intro σ τ hσ hτ a b
    exact (hτ a b).trans (hσ (τ a) (τ b))
  inv_mem' := by
    intro σ hσ a b
    simpa using (hσ (σ.symm a) (σ.symm b)).symm

theorem coordinates (adj : Fin 10 → Fin 10 → Bool)
    (hdeg : ∀ x, (Finset.univ.filter (fun y => adj x y = true)).card = 3)
    (hconn : ∀ x y, Relation.ReflTransGen (fun a b => adj a b = true) x y)
    (htrans : ∀ x y, ∃ φ : Equiv.Perm (Fin 10), φ x = y ∧ ∀ a b, adj a b = adj (φ a) (φ b)) :
    ∃ E : V ≃ Fin 10, ∀ k x y, adj (E x) (E y) = adj (E (shift k x)) (E (shift k y)) := by
  classical
  let A := preserving adj
  let : MulAction A (Fin 10) := MulAction.compHom _ A.subtype
  let : Fintype A := Fintype.ofFinite A
  let : Fintype (MulAction.orbit A (0 : Fin 10)) := Fintype.ofFinite _
  let : Fintype (MulAction.stabilizer A (0 : Fin 10)) := Fintype.ofFinite _
  let o : MulAction.orbit A (0 : Fin 10) ≃ Fin 10 :=
    Equiv.ofBijective Subtype.val ⟨Subtype.val_injective, fun z => by
      obtain ⟨f, hf, h⟩ := htrans 0 z
      exact ⟨⟨z, ⟨⟨f, h⟩, hf⟩⟩, rfl⟩⟩
  have hdiv : 10 ∣ Fintype.card A := by
    refine ⟨Fintype.card (MulAction.stabilizer A (0 : Fin 10)), ?_⟩
    have horbit : Fintype.card (MulAction.orbit A (0 : Fin 10)) = 10 := by
      simpa using Fintype.card_congr o
    simpa only [horbit] using (MulAction.card_orbit_mul_card_stabilizer_eq_card_group
      (G := A) (0 : Fin 10)).symm
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card (G := A) 5 (dvd_trans (by decide : 5 ∣ 10) hdiv)
  let σ : Equiv.Perm (Fin 10) := g
  have hσ : orderOf σ = 5 := (Subgroup.orderOf_coe g).trans hg
  have hor (x : Fin 10) (hx : σ x ≠ x) : orderOf (σ.cycleOf x) = 5 := by
    rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp
      (hσ ▸ σ.orderOf_cycleOf_dvd_orderOf x) with h | h
    · exact ((σ.isCycle_cycleOf hx).ne_one (orderOf_eq_one_iff.mp h)).elim
    · exact h
  have hcard (x : Fin 10) (hx : σ x ≠ x) : (σ.cycleOf x).support.card = 5 :=
    (σ.isCycle_cycleOf hx).orderOf.symm.trans (hor x hx)
  let F (x : Fin 10) (i : Fin 5) := (σ ^ i.val) x
  have inCycle (x : Fin 10) (i : Fin 5) : σ.SameCycle x (F x i) := ⟨(i.val : ℤ), by simp [F]⟩
  have hinj (x : Fin 10) (hx : σ x ≠ x) : Function.Injective (F x) := by
    intro i j h
    apply Fin.ext
    apply (σ.isCycleOn_support_cycleOf x).injOn_pow_apply
      ((σ.mem_support_cycleOf_iff' hx).mpr (Equiv.Perm.SameCycle.refl σ x)) _ _ h
    · simp [hcard x hx]
    · simp [hcard x hx]
  have hpres (n : ℕ) (x y : Fin 10) : adj x y = adj ((σ ^ n) x) ((σ ^ n) y) :=
    (A.pow_mem g.property n) x y
  have hfix (x y : Fin 10) (ha : adj x y = true) (hx : σ x = x) : σ y = y := by
    by_contra hy
    have hpow (n : ℕ) : (σ ^ n) x = x := by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ, Equiv.Perm.mul_apply, hx, ih]
    let e : Fin 5 ↪ Fin 10 := ⟨F y, hinj y hy⟩
    have hsub : Finset.univ.map e ⊆ Finset.univ.filter (fun v => adj x v = true) := by
      intro v hv
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hv
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa only [e, Function.Embedding.coeFn_mk, F, hpow] using (hpres i.val x y).symm.trans ha
    have H := Finset.card_le_card hsub
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fin, hdeg x] at H
    omega
  have hfree (x : Fin 10) : σ x ≠ x := by
    intro hx
    have hall (y : Fin 10) : σ y = y := by
      induction hconn x y with
      | refl => exact hx
      | tail _ hstep ih => exact hfix _ _ hstep ih
    have he : σ = 1 := Equiv.ext hall
    simp [he] at hσ
  let x : Fin 10 := 0
  let S := Finset.univ.image (F x)
  have hS : S.card = 5 := by simp [S, Finset.card_image_of_injective, hinj x (hfree x)]
  obtain ⟨y, -, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show S.card < (Finset.univ : Finset (Fin 10)).card by rw [hS, Finset.card_univ, Fintype.card_fin]; decide)
  have hxy : ¬ σ.SameCycle x y := by
    intro h
    obtain ⟨i, hi, he⟩ := h.exists_pow_eq_of_mem_support (Equiv.Perm.mem_support.mpr (hfree x))
    rw [hcard x (hfree x)] at hi
    exact hy (Finset.mem_image.mpr ⟨⟨i,hi⟩, Finset.mem_univ _, he⟩)
  let Q : V → Fin 10 := Sum.elim (F x) (F y)
  have hQ : Function.Injective Q := by
    intro u v h
    rcases u with i | i <;> rcases v with j | j
    · exact congrArg Sum.inl (hinj x (hfree x) h)
    · exfalso
      change F x i = F y j at h
      have hyj := inCycle y j
      rw [← h] at hyj
      exact hxy ((inCycle x i).trans hyj.symm)
    · exfalso
      change F y i = F x j at h
      have hyi := inCycle y i
      rw [h] at hyi
      exact hxy ((inCycle x j).trans hyi.symm)
    · exact congrArg Sum.inr (hinj y (hfree y) h)
  let E := Equiv.ofBijective Q ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hQ, by simp [V]⟩)
  refine ⟨E, ?_⟩
  have hsh (k : Fin 5) (u : V) : E (shift k u) = (σ ^ k.val) (E u) := by
    rcases u with i | i
    all_goals
      change (σ ^ (i + k).val) _ = (σ ^ k.val) ((σ ^ i.val) _)
      have h5 (m : ℕ) : σ ^ (m % 5) = σ ^ m := by
        simpa only [hσ] using pow_mod_orderOf σ m
      rw [Fin.val_add, h5, Nat.add_comm, pow_add, Equiv.Perm.mul_apply]
  intro k u v
  rw [hsh, hsh]
  exact hpres k.val (E u) (E v)

end LovaszVtHamiltonianDag.FiveOrbit



namespace LovaszVtHamiltonianDag.FiveOrbit

open LovaszVtHamiltonianDag.Specs

private noncomputable def codeNat {n : ℕ} (f : Fin n → Bool) : ℕ :=
  Finset.equivBitIndices.symm ((Finset.univ.filter (fun i => f i)).image Fin.val)

private theorem codeNat_read_iff {n : ℕ} (f : Fin n → Bool) (i : ℕ) :
    (codeNat f).testBit i = true ↔ ∃ j : Fin n, f j = true ∧ j.val = i := by
  have h : (codeNat f).bitIndices.toFinset =
      ((Finset.univ.filter fun j => f j).image Fin.val) := Finset.equivBitIndices.apply_symm_apply _
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset, h]
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]

private noncomputable def code {n : ℕ} (f : Fin n → Bool) : Fin (2^n) :=
  ⟨codeNat f, by
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    by_contra! hh
    have ht : (codeNat f).testBit i = true := Bool.eq_true_of_not_eq_false hh
    obtain ⟨j, -, hj⟩ := (codeNat_read_iff f i).mp ht
    exact (not_le_of_gt j.isLt) (hj ▸ hi)⟩

private theorem code_read {n : ℕ} (f : Fin n → Bool) (i : Fin n) :
    (code f).val.testBit i.val = f i := by
  apply Bool.eq_iff_iff.mpr
  change ((codeNat f).testBit i.val = true ↔ _)
  rw [codeNat_read_iff]
  constructor
  · rintro ⟨j, hj, he⟩
    simpa only [Fin.ext he] using hj
  · intro h
    exact ⟨i,h,rfl⟩

private noncomputable def insideCode (f : Fin 5 → Bool) : Fin 4 :=
  code (fun i : Fin 2 => if i = 0 then f 1 else f 2)

private theorem inside_code_spec (f : Fin 5 → Bool) (h0 : f 0 = false) (hs : ∀ d, f d = f (-d))
    (d : Fin 5) : inside (insideCode f).val d = f d := by
  fin_cases d
  · change false = f 0
    exact h0.symm
  · change inside (insideCode f).val 1 = f 1
    rw [inside, ite_eq_right (by decide : (1 : Fin 5) ≠ 0), ite_eq_left (by decide : (1 : Fin 5) = 1 ∨ (1 : Fin 5) = 4)]
    exact code_read _ (0 : Fin 2)
  · change inside (insideCode f).val 2 = f 2
    rw [inside, ite_eq_right (by decide : (2 : Fin 5) ≠ 0), ite_eq_right (by decide : ¬ ((2 : Fin 5) = 1 ∨ (2 : Fin 5) = 4))]
    exact code_read _ (1 : Fin 2)
  · change inside (insideCode f).val 3 = f 3
    rw [hs 3, show -(3 : Fin 5) = 2 by decide, inside, ite_eq_right (by decide : (3 : Fin 5) ≠ 0),
      ite_eq_right (by decide : ¬ ((3 : Fin 5) = 1 ∨ (3 : Fin 5) = 4))]
    exact code_read _ (1 : Fin 2)
  · change inside (insideCode f).val 4 = f 4
    rw [hs 4, show -(4 : Fin 5) = 1 by decide, inside, ite_eq_right (by decide : (4 : Fin 5) ≠ 0),
      ite_eq_left (by decide : (4 : Fin 5) = 1 ∨ (4 : Fin 5) = 4)]
    exact code_read _ (0 : Fin 2)

theorem cubic_vertex_transitive_ten_has_path (adj : Fin 10 → Fin 10 → Bool)
    (hloop : ∀ x, adj x x = false) (hsym : ∀ x y, adj x y = adj y x)
    (hdeg : ∀ x, (Finset.univ.filter (fun y => adj x y = true)).card = 3)
    (hconn : ∀ x y, Relation.ReflTransGen (fun a b => adj a b = true) x y)
    (htrans : ∀ x y, ∃ φ : Equiv.Perm (Fin 10), φ x = y ∧ ∀ a b, adj a b = adj (φ a) (φ b)) :
    HasHamiltonianPathPerm 10 adj := by
  classical
  obtain ⟨E, hE⟩ := coordinates adj hdeg hconn htrans
  let G (x y : V) := adj (E x) (E y)
  let left (i : Fin 5) := G (.inl 0) (.inl i)
  let right (i : Fin 5) := G (.inr 0) (.inr i)
  let cross (i : Fin 5) := G (.inl 0) (.inr i)
  have hshift (k : Fin 5) (u v : V) : G u v = G (shift k u) (shift k v) := hE k u v
  have hsL (i j : Fin 5) : G (.inl i) (.inl j) = left (j - i) := by
    simpa [left, shift, sub_eq_add_neg] using hshift (-i) (.inl i) (.inl j)
  have hsR (i j : Fin 5) : G (.inr i) (.inr j) = right (j - i) := by
    simpa [right, shift, sub_eq_add_neg] using hshift (-i) (.inr i) (.inr j)
  have hlr (i j : Fin 5) : G (.inl i) (.inr j) = cross (j - i) := by
    simpa [cross, shift, sub_eq_add_neg] using hshift (-i) (.inl i) (.inr j)
  have hrl (i j : Fin 5) : G (.inr i) (.inl j) = cross (i - j) :=
    (hsym _ _).trans (hlr j i)
  let a := insideCode left
  let b := insideCode right
  let c := code cross
  have hLs (d : Fin 5) : left d = left (-d) := by
    change G (.inl 0) (.inl d) = _
    exact (hsym _ _).trans (by simpa only [zero_sub] using hsL d 0)
  have hRs (d : Fin 5) : right d = right (-d) := by
    change G (.inr 0) (.inr d) = _
    exact (hsym _ _).trans (by simpa only [zero_sub] using hsR d 0)
  have hM (u v : V) : G u v = model a.val b.val c.val u v := by
    rcases u with i | i <;> rcases v with j | j
    · exact (hsL i j).trans (inside_code_spec left (hloop _) hLs _).symm
    · exact (hlr i j).trans (code_read cross _).symm
    · exact (hrl i j).trans (code_read cross _).symm
    · exact (hsR i j).trans (inside_code_spec right (hloop _) hRs _).symm
  have hD (x : V) : degree (model a.val b.val c.val) x = 3 := by
    have hmap : (Finset.univ.filter (fun y => model a.val b.val c.val x y = true)).map
        E.toEmbedding = Finset.univ.filter (fun z => adj (E x) z = true) := by
      ext z
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact (hM x y).trans hy
      · intro hz
        refine ⟨E.symm z, ?_, E.apply_symm_apply z⟩
        rw [← hM]
        simpa only [G, E.apply_symm_apply] using hz
    have hh := congrArg Finset.card hmap
    rwa [Finset.card_map, hdeg] at hh
  have hC : c.val ≠ 0 := by
    intro hzero
    let lane (x : V) : Bool := Sum.elim (fun _ => false) (fun _ => true) x
    have he (x y : Fin 10) (h : adj x y = true) : lane (E.symm x) = lane (E.symm y) := by
      have hm : model a.val b.val c.val (E.symm x) (E.symm y) = true := by
        rw [← hM]
        simpa only [G, E.apply_symm_apply] using h
      rcases hx : E.symm x with i | i <;> rcases hy : E.symm y with j | j
      · rfl
      · simp [model, hzero, hx, hy] at hm
      · simp [model, hzero, hx, hy] at hm
      · rfl
    have hr (z : Fin 10) : lane (E.symm (E (.inl 0))) = lane (E.symm z) := by
      induction hconn (E (.inl 0)) z with
      | refl => rfl
      | tail _ hedge ih => exact ih.trans (he _ _ hedge)
    simpa [lane] using hr (E (.inr 0))
  obtain ⟨P, hP⟩ := model_path a b c (hD (.inl 0)) (hD (.inr 0)) hC
  refine ⟨P.trans E, fun i j hij => ?_⟩
  exact (hM (P i) (P j)).trans (hP i j hij)

end LovaszVtHamiltonianDag.FiveOrbit






open scoped Classical

namespace LovaszVtHamiltonianDag.RegularityAndDiracHalfDegreeVtEliminator

private def Along {m n : ℕ} (adj : Fin n → Fin n → Bool) (p : Fin m ↪ Fin n) : Prop :=
  ∀ i j : Fin m, i.val + 1 = j.val → adj (p i) (p j) = true

private def HasPath {n : ℕ} (adj : Fin n → Fin n → Bool) (m : ℕ) : Prop :=
  ∃ p : Fin m ↪ Fin n, Along adj p

private def nbr {n : ℕ} (adj : Fin n → Fin n → Bool) (a : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun b => adj a b = true)

private theorem prepend {k n : ℕ} {adj : Fin n → Fin n → Bool}
    (p : Fin (k + 1) ↪ Fin n) (hp : Along adj p)
    (x : Fin n) (hx : ∀ i, x ≠ p i) (ha : adj x (p 0) = true) :
    HasPath adj (k + 2) := by
  let g : Fin (k + 2) → Fin n := Fin.cases x p
  have hg : Function.Injective g := by
    intro i j h
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => rfl
      | succ j => exact (hx j h).elim
    | succ i =>
      induction j using Fin.cases with
      | zero => exact (hx i h.symm).elim
      | succ j => exact congrArg Fin.succ (p.injective h)
  refine ⟨⟨g, hg⟩, ?_⟩
  intro i j h
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => simp at h
    | succ j =>
      change adj x (p j) = true
      have hj : j = 0 := by apply Fin.ext; simp at h; simpa using h
      simpa [hj] using ha
  | succ i =>
    induction j using Fin.cases with
    | zero => simp at h
    | succ j =>
      exact hp i j (by simp at h; omega)

private theorem reverse_along {m n : ℕ} {adj : Fin n → Fin n → Bool}
    (hsym : ∀ a b, adj a b = adj b a) (p : Fin m ↪ Fin n) (hp : Along adj p) :
    Along adj (Fin.revPerm.toEmbedding.trans p) := by
  intro i j hij
  change adj (p i.rev) (p j.rev) = true
  rw [hsym]
  apply hp
  simp only [Fin.val_rev]
  omega

private theorem close_path {k n : ℕ} {adj : Fin n → Fin n → Bool}
    (hsym : ∀ a b, adj a b = adj b a) (p : Fin (k + 1) ↪ Fin n)
    (hp : Along adj p) (a : Fin k) (h₀ : adj (p 0) (p a.succ) = true)
    (h₁ : adj (p (Fin.last k)) (p a.castSucc) = true) :
    ∃ q : Fin (k + 1) ↪ Fin n, Along adj q ∧ adj (q (Fin.last k)) (q 0) = true := by
  let turn (i : Fin (k + 1)) : Fin (k + 1) :=
    ⟨if i.val ≤ a.val then i.val else k + 1 + a.val - i.val, by
      split <;> omega⟩
  have hinj : Function.Injective turn := by
    intro i j h
    have hval := congrArg Fin.val h
    change (if i.val ≤ a.val then i.val else k + 1 + a.val - i.val) =
      (if j.val ≤ a.val then j.val else k + 1 + a.val - j.val) at hval
    apply Fin.ext
    split_ifs at hval <;> omega
  let q := (⟨turn, hinj⟩ : Fin (k + 1) ↪ Fin (k + 1)).trans p
  have hleft (i : Fin (k + 1)) (hi : i.val ≤ a.val) : turn i = i :=
    Fin.ext (ite_eq_left hi)
  have hright (i : Fin (k + 1)) (hi : a.val < i.val) :
      (turn i).val = k + 1 + a.val - i.val := ite_eq_right (not_le.mpr hi)
  refine ⟨q, ?_, ?_⟩
  · intro i j hij
    change adj (p (turn i)) (p (turn j)) = true
    by_cases hj : j.val ≤ a.val
    · rw [hleft i (by omega), hleft j hj]
      exact hp i j hij
    · by_cases hi : i.val ≤ a.val
      · rw [hleft i hi, show i = a.castSucc by apply Fin.ext; simp; omega,
          show turn j = Fin.last k by apply Fin.ext; rw [hright j (by omega)]; simp; omega,
          hsym]
        exact h₁
      · rw [hsym]
        apply hp
        rw [hright i (by omega), hright j (by omega)]
        omega
  · change adj (p (turn (Fin.last k))) (p (turn 0)) = true
    rw [hleft 0 (by simp), show turn (Fin.last k) = a.succ by
      apply Fin.ext
      rw [hright _ (by simp [a.isLt])]
      simp; omega, hsym]
    exact h₀

private theorem rotate_prepend {k n : ℕ} {adj : Fin n → Fin n → Bool}
    (q : Fin (k + 1) ↪ Fin n) (hq : Along adj q) (hc : adj (q (Fin.last k)) (q 0) = true)
    (a : Fin (k + 1)) (x : Fin n) (hx : ∀ i, x ≠ q i) (ha : adj x (q a) = true) :
    HasPath adj (k + 2) := by
  let rotation (i : Fin (k + 1)) : Fin (k + 1) :=
    ⟨if a.val + i.val ≤ k then a.val + i.val else a.val + i.val - (k + 1), by
      split <;> omega⟩
  have hinj : Function.Injective rotation := by
    intro i j h
    have hval := congrArg Fin.val h
    change (if a.val + i.val ≤ k then a.val + i.val else a.val + i.val - (k + 1)) =
      (if a.val + j.val ≤ k then a.val + j.val else a.val + j.val - (k + 1)) at hval
    apply Fin.ext
    split_ifs at hval <;> omega
  let p := (⟨rotation, hinj⟩ : Fin (k + 1) ↪ Fin (k + 1)).trans q
  have h0 : rotation 0 = a := by apply Fin.ext; simp [rotation, Nat.le_of_lt_succ a.isLt]
  apply prepend p _ x (fun i => hx (rotation i)) _
  · intro i j hij
    change adj (q (rotation i)) (q (rotation j)) = true
    have step : (rotation i).val + 1 = (rotation j).val ∨
        (rotation i = Fin.last k ∧ rotation j = 0) := by
      simp only [Fin.ext_iff, Fin.val_last, Fin.val_zero, rotation]
      split_ifs <;> omega
    rcases step with h | ⟨h₁, h₂⟩
    · exact hq _ _ h
    · rwa [h₁, h₂]
  · change adj x (q (rotation 0)) = true
    rwa [h0]

private theorem cross_edge {n m : ℕ} {adj : Fin n → Fin n → Bool}
    (hloop : ∀ a, adj a a = false) (hsym : ∀ a b, adj a b = adj b a)
    (hdeg : ∀ a, n - 1 ≤ 2 * (nbr adj a).card) (hm : 0 < m) (hmn : m < n)
    (p : Fin m ↪ Fin n) : ∃ (x : Fin n) (a : Fin m), (∀ i, x ≠ p i) ∧ adj x (p a) = true := by
  let T := Finset.univ.map p
  have hcard : T.card = m := by simp [T]
  have hmem (i : Fin m) : p i ∈ T := Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hiff (x : Fin n) : x ∉ T ↔ ∀ i, x ≠ p i := by
    simp [T, Finset.mem_map, eq_comm]
  by_contra! h
  have hout : ∃ x : Fin n, x ∉ T := by
    by_contra! h'
    have hall : T = Finset.univ := Finset.eq_univ_of_forall h'
    simp [hall] at hcard
    omega
  obtain ⟨x, hx⟩ := hout
  let a : Fin m := ⟨0, hm⟩
  have hy : p a ∈ T := hmem a
  let U := Finset.univ \ T
  have hxU : x ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩
  have hU : U.card = n - m := by
    simp [U, Finset.card_sdiff_of_subset (Finset.subset_univ T), hcard]
  have hdx : (nbr adj x).card ≤ (U.erase x).card := by
    apply Finset.card_le_card
    intro y hy'
    have hxy := (Finset.mem_filter.mp hy').2
    have hyx : y ≠ x := by
      rintro rfl
      simp [hloop] at hxy
    refine Finset.mem_erase.mpr ⟨hyx, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro hyT
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hyT
    exact h x i ((hiff x).mp hx) hxy
  have hdy : (nbr adj (p a)).card ≤ (T.erase (p a)).card := by
    apply Finset.card_le_card
    intro y hy'
    have hay := (Finset.mem_filter.mp hy').2
    have hya : y ≠ p a := by
      rintro rfl
      simp [hloop] at hay
    refine Finset.mem_erase.mpr ⟨hya, ?_⟩
    by_contra hyT
    exact h y a ((hiff y).mp hyT) ((hsym _ _).trans hay)
  rw [Finset.card_erase_of_mem hxU, hU] at hdx
  rw [Finset.card_erase_of_mem hy, hcard] at hdy
  have h₁ := hdeg x
  have h₂ := hdeg (p a)
  omega

private theorem find_indices {k n : ℕ} {adj : Fin n → Fin n → Bool}
    (hloop : ∀ a, adj a a = false) (hdeg : ∀ a, n - 1 ≤ 2 * (nbr adj a).card)
    (hk : k + 1 < n) (p : Fin (k + 1) ↪ Fin n)
    (hfirst : ∀ x, adj (p 0) x = true → ∃ i, p i = x)
    (hlast : ∀ x, adj (p (Fin.last k)) x = true → ∃ i, p i = x) :
    ∃ a : Fin k, adj (p 0) (p a.succ) = true ∧ adj (p (Fin.last k)) (p a.castSucc) = true := by
  let A := Finset.univ.filter (fun i : Fin k => adj (p 0) (p i.succ) = true)
  let B := Finset.univ.filter (fun i : Fin k => adj (p (Fin.last k)) (p i.castSucc) = true)
  have hA : A.map ((Fin.succEmb k).trans p) = nbr adj (p 0) := by
    ext x
    simp only [A, nbr, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hx
      obtain ⟨i, rfl⟩ := hfirst x hx
      induction i using Fin.cases with
      | zero => simp [hloop] at hx
      | succ i => exact ⟨i, hx, rfl⟩
  have hB : B.map (Fin.castSuccEmb.trans p) = nbr adj (p (Fin.last k)) := by
    ext x
    simp only [B, nbr, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hx
      obtain ⟨i, rfl⟩ := hlast x hx
      induction i using Fin.lastCases with
      | last => simp [hloop] at hx
      | cast i => exact ⟨i, hx, rfl⟩
  have h₁ := hdeg (p 0)
  have h₂ := hdeg (p (Fin.last k))
  rw [← hA, Finset.card_map] at h₁
  rw [← hB, Finset.card_map] at h₂
  by_contra! hab
  have hd : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hi hj
    exact hab i (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  have hbnd := Finset.card_le_univ (A ∪ B)
  rw [Finset.card_union_of_disjoint hd, Fintype.card_fin] at hbnd
  omega

theorem dirac_half_deg_vt_ok : LovaszVtHamiltonianDag.Specs.RegularityAndDiracHalfDegreeVtEliminatorSpec := by
  intro n adj hn hloop hsym _ hdeg
  classical
  change ∀ a, n - 1 ≤ 2 * (nbr adj a).card at hdeg
  have hOne : HasPath adj 1 := by
    refine ⟨⟨fun _ => ⟨0, by omega⟩, fun a b _ => Subsingleton.elim a b⟩, ?_⟩
    intro i j hij
    have hi := i.isLt
    have hj := j.isLt
    omega
  have hpos : 1 ≤ Nat.findGreatest (HasPath adj) n := Nat.le_findGreatest hn hOne
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Nat.findGreatest (HasPath adj) n ≠ 0)
  change Nat.findGreatest (HasPath adj) n = k + 1 at hk
  have hkn : k + 1 ≤ n := by rw [← hk]; exact Nat.findGreatest_le n
  have hm : HasPath adj (k + 1) := hk ▸ Nat.findGreatest_spec hn hOne
  obtain ⟨p, hp⟩ := hm
  have hfull : k + 1 = n := by
    by_contra! h
    have hlt : k + 1 < n := lt_of_le_of_ne hkn h
    have hmax : ¬ HasPath adj (k + 2) := fun h' => by
      have hb := Nat.le_findGreatest (P := HasPath adj) (show k + 2 ≤ n by omega) h'
      omega
    have hfirst (x : Fin n) (hx : adj (p 0) x = true) : ∃ i, p i = x := by
      by_contra! h'
      exact hmax (prepend p hp x (fun i => Ne.symm (h' i)) ((hsym x (p 0)).trans hx))
    have hlast (x : Fin n) (hx : adj (p (Fin.last k)) x = true) : ∃ i, p i = x := by
      by_contra! h'
      exact hmax (prepend (Fin.revPerm.toEmbedding.trans p) (reverse_along hsym p hp) x
        (fun i => Ne.symm (h' i.rev)) ((hsym x (p (Fin.last k))).trans hx))
    obtain ⟨i, hi, hi'⟩ := find_indices hloop hdeg hlt p hfirst hlast
    obtain ⟨q, hq, hc⟩ := close_path hsym p hp i hi hi'
    obtain ⟨x, a, hx, ha⟩ := cross_edge hloop hsym hdeg (by omega) hlt q
    exact hmax (rotate_prepend q hq hc a x hx ha)
  subst n
  exact ⟨Equiv.ofBijective p ⟨p.injective, Finite.injective_iff_surjective.mp p.injective⟩, hp⟩


theorem max_degree_two_has_path {n : ℕ} {adj : Fin n → Fin n → Bool}
    (hn : 1 ≤ n) (hsym : ∀ a b, adj a b = adj b a)
    (hconn : ∀ a b, Relation.ReflTransGen (fun a b => adj a b = true) a b)
    (hdeg : ∀ a, (nbr adj a).card ≤ 2) :
    LovaszVtHamiltonianDag.Specs.HasHamiltonianPathPerm n adj := by
  classical
  have hOne : HasPath adj 1 := by
    refine ⟨⟨fun _ => ⟨0, by omega⟩, fun a b _ => Subsingleton.elim a b⟩, ?_⟩
    intro i j hij
    have hi := i.isLt
    have hj := j.isLt
    omega
  have hpos : 1 ≤ Nat.findGreatest (HasPath adj) n := Nat.le_findGreatest hn hOne
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Nat.findGreatest (HasPath adj) n ≠ 0)
  change Nat.findGreatest (HasPath adj) n = k + 1 at hk
  have hkn : k + 1 ≤ n := by rw [← hk]; exact Nat.findGreatest_le n
  have hm : HasPath adj (k + 1) := hk ▸ Nat.findGreatest_spec hn hOne
  obtain ⟨p, hp⟩ := hm
  have hfull : k + 1 = n := by
    by_contra! h
    have hlt : k + 1 < n := lt_of_le_of_ne hkn h
    have hmax : ¬ HasPath adj (k + 2) := fun h' => by
      have hb := Nat.le_findGreatest (P := HasPath adj) (show k + 2 ≤ n by omega) h'
      omega
    have hfirst (x : Fin n) (hx : adj (p 0) x = true) : ∃ i, p i = x := by
      by_contra! h'
      exact hmax (prepend p hp x (fun i => Ne.symm (h' i)) ((hsym x (p 0)).trans hx))
    have hlast (x : Fin n) (hx : adj (p (Fin.last k)) x = true) : ∃ i, p i = x := by
      by_contra! h'
      exact hmax (prepend (Fin.revPerm.toEmbedding.trans p) (reverse_along hsym p hp) x
        (fun i => Ne.symm (h' i.rev)) ((hsym x (p (Fin.last k))).trans hx))
    have hclosed (i : Fin (k + 1)) (x : Fin n) (he : adj (p i) x = true) :
        ∃ a, p a = x := by
      by_cases h0 : i = 0
      · subst i
        exact hfirst x he
      by_cases hl : i = Fin.last k
      · subst i
        exact hlast x he
      by_contra! hx
      have hpos : 0 < i.val := Nat.pos_of_ne_zero (fun h => h0 (Fin.ext h))
      have hi : i.val < k := lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt)
        (fun h => hl (Fin.ext h))
      let a : Fin (k + 1) := ⟨i.val - 1, by omega⟩
      let b : Fin (k + 1) := ⟨i.val + 1, by omega⟩
      have hab : p a ≠ p b := fun h => by
        have hv := congrArg Fin.val (p.injective h)
        change i.val - 1 = i.val + 1 at hv
        omega
      have ha : p a ∈ nbr adj (p i) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hsym]
        exact hp a i (by change i.val - 1 + 1 = i.val; omega)
      have hb : p b ∈ nbr adj (p i) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp i b rfl⟩
      have hxm : x ∈ nbr adj (p i) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
      have hs : ({p a, p b, x} : Finset (Fin n)) ⊆ nbr adj (p i) := by
        intro y hy
        simp only [Finset.mem_insert,Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact ha
        · exact hb
        · exact hxm
      have hc := Finset.card_le_card hs
      rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, hab, hx a, or_self, not_false_eq_true]),
        Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton, hx b, not_false_eq_true]),
        Finset.card_singleton] at hc
      have hd := hdeg (p i)
      omega
    have hspan (x : Fin n) : ∃ i, p i = x := by
      have hreach := hconn (p 0) x
      induction hreach with
      | refl => exact ⟨0,rfl⟩
      | tail _ he ih =>
        obtain ⟨i,rfl⟩ := ih
        exact hclosed i _ he
    have hcard := Fintype.card_le_of_surjective p hspan
    simp only [Fintype.card_fin] at hcard
    omega
  subst n
  exact ⟨Equiv.ofBijective p ⟨p.injective, Finite.injective_iff_surjective.mp p.injective⟩, hp⟩

private theorem find_indices_of_lt {k n d : ℕ} {adj : Fin n → Fin n → Bool}
    (hloop : ∀ a, adj a a = false) (hdeg : ∀ a, (nbr adj a).card = d)
    (hk : k < 2*d) (p : Fin (k + 1) ↪ Fin n)
    (hfirst : ∀ x, adj (p 0) x = true → ∃ i, p i = x)
    (hlast : ∀ x, adj (p (Fin.last k)) x = true → ∃ i, p i = x) :
    ∃ a : Fin k, adj (p 0) (p a.succ) = true ∧ adj (p (Fin.last k)) (p a.castSucc) = true := by
  let A := Finset.univ.filter (fun i : Fin k => adj (p 0) (p i.succ) = true)
  let B := Finset.univ.filter (fun i : Fin k => adj (p (Fin.last k)) (p i.castSucc) = true)
  have hA : A.map ((Fin.succEmb k).trans p) = nbr adj (p 0) := by
    ext x
    simp only [A, nbr, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hx
      obtain ⟨i, rfl⟩ := hfirst x hx
      induction i using Fin.cases with
      | zero => simp [hloop] at hx
      | succ i => exact ⟨i, hx, rfl⟩
  have hB : B.map (Fin.castSuccEmb.trans p) = nbr adj (p (Fin.last k)) := by
    ext x
    simp only [B, nbr, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hx
      obtain ⟨i, rfl⟩ := hlast x hx
      induction i using Fin.lastCases with
      | last => simp [hloop] at hx
      | cast i => exact ⟨i, hx, rfl⟩
  have h₁ := hdeg (p 0)
  have h₂ := hdeg (p (Fin.last k))
  rw [← hA, Finset.card_map] at h₁
  rw [← hB, Finset.card_map] at h₂
  by_contra! hab
  have hd : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hi hj
    exact hab i (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  have hbnd := Finset.card_le_univ (A ∪ B)
  rw [Finset.card_union_of_disjoint hd, Fintype.card_fin] at hbnd
  omega


private theorem rotate_end {k n : ℕ} {adj : Fin n → Fin n → Bool}
    (hsym : ∀ a b, adj a b = adj b a) (p : Fin (k + 1) ↪ Fin n)
    (hp : Along adj p) (a : Fin k)
    (h₁ : adj (p (Fin.last k)) (p a.castSucc) = true) :
    ∃ q : Fin (k + 1) ↪ Fin n, Along adj q ∧
      q (Fin.last k) = p a.succ ∧ ∀ i, ∃ j, q i = p j := by
  let turn (i : Fin (k + 1)) : Fin (k + 1) :=
    ⟨if i.val ≤ a.val then i.val else k + 1 + a.val - i.val, by split <;> omega⟩
  have hinj : Function.Injective turn := by
    intro i j h
    have hval := congrArg Fin.val h
    change (if i.val ≤ a.val then i.val else k + 1 + a.val - i.val) =
      (if j.val ≤ a.val then j.val else k + 1 + a.val - j.val) at hval
    apply Fin.ext
    split_ifs at hval <;> omega
  let q := (⟨turn, hinj⟩ : Fin (k + 1) ↪ Fin (k + 1)).trans p
  have hleft (i : Fin (k + 1)) (hi : i.val ≤ a.val) : turn i = i :=
    Fin.ext (ite_eq_left hi)
  have hright (i : Fin (k + 1)) (hi : a.val < i.val) :
      (turn i).val = k + 1 + a.val - i.val := ite_eq_right (not_le.mpr hi)
  refine ⟨q, ?_, ?_, fun i => ⟨turn i,rfl⟩⟩
  · intro i j hij
    change adj (p (turn i)) (p (turn j)) = true
    by_cases hj : j.val ≤ a.val
    · rw [hleft i (by omega), hleft j hj]
      exact hp i j hij
    · by_cases hi : i.val ≤ a.val
      · rw [hleft i hi, show i = a.castSucc by apply Fin.ext; simp; omega,
          show turn j = Fin.last k by apply Fin.ext; rw [hright j (by omega)]; simp; omega,
          hsym]
        exact h₁
      · rw [hsym]
        apply hp
        rw [hright i (by omega), hright j (by omega)]
        omega
  · change p (turn (Fin.last k)) = p a.succ
    congr 1
    apply Fin.ext
    rw [hright _ (by simp [a.isLt])]
    simp
    omega

private theorem connected_cross {k n : ℕ} {adj : Fin n → Fin n → Bool}
    (hsym : ∀ a b, adj a b = adj b a)
    (hconn : ∀ a b, Relation.ReflTransGen (fun a b => adj a b = true) a b)
    (p : Fin (k + 1) ↪ Fin n) (x : Fin n) (hx : ∀ i, x ≠ p i) :
    ∃ y : Fin n, ∃ i : Fin (k + 1), (∀ j, y ≠ p j) ∧ adj y (p i) = true := by
  by_contra! h
  have hspan (y : Fin n) (hy : Relation.ReflTransGen (fun a b => adj a b = true) (p 0) y) :
      ∃ i, p i = y := by
    induction hy with
    | refl => exact ⟨0,rfl⟩
    | tail _ he ih =>
      obtain ⟨i,rfl⟩ := ih
      by_contra! hnone
      exact h _ i (fun j hj => hnone j hj.symm) ((hsym _ _).trans he)
  obtain ⟨i,hi⟩ := hspan x (hconn _ _)
  exact hx i hi.symm

private theorem endpoint_twins {k n d : ℕ} {adj : Fin n → Fin n → Bool}
    (hloop : ∀ a, adj a a = false) (hsym : ∀ a b, adj a b = adj b a)
    (hconn : ∀ a b, Relation.ReflTransGen (fun a b => adj a b = true) a b)
    (hdeg : ∀ a, (nbr adj a).card = d)
    (hbound : k ≤ 2 * d) (hsize : n = k + 2) (hmax : ¬ HasPath adj (k + 2))
    (p : Fin (k + 1) ↪ Fin n) (hp : Along adj p)
    (x : Fin n) (hx : ∀ i, x ≠ p i) :
    nbr adj x = nbr adj (p 0) := by
  classical
  let A := Finset.univ.filter (fun i : Fin k => adj (p 0) (p i.succ) = true)
  let B := Finset.univ.filter (fun i : Fin k => adj (p (Fin.last k)) (p i.castSucc) = true)
  have hin (q : Fin (k + 1) ↪ Fin n) (hq : Along adj q) {y : Fin n}
      (he : adj (q 0) y = true) : ∃ i, q i = y := by
    by_contra! h
    exact hmax (prepend q hq y (fun i e => h i e.symm) ((hsym _ _).trans he))
  have hinLast (q : Fin (k + 1) ↪ Fin n) (hq : Along adj q) {y : Fin n}
      (he : adj (q (Fin.last k)) y = true) : ∃ i, q i = y := by
    have h := hin (Fin.revPerm.toEmbedding.trans q) (reverse_along hsym q hq) (y := y)
    have hzero : (0 : Fin (k + 1)).rev = Fin.last k := by apply Fin.ext; simp
    obtain ⟨i,hi⟩ := h (by simpa only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
      Fin.revPerm_apply, hzero] using he)
    exact ⟨i.rev,hi⟩
  have hA : A.map ((Fin.succEmb k).trans p) = nbr adj (p 0) := by
    ext y
    simp only [A, nbr, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact hi
    · intro hy
      obtain ⟨i,rfl⟩ := hin p hp hy
      induction i using Fin.cases with
      | zero => simp only [hloop, Bool.false_eq_true] at hy
      | succ i => exact ⟨i,hy,rfl⟩
  have hB : B.map (Fin.castSuccEmb.trans p) = nbr adj (p (Fin.last k)) := by
    ext y
    simp only [B, nbr, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact hi
    · intro hy
      obtain ⟨i,rfl⟩ := hinLast p hp hy
      induction i using Fin.lastCases with
      | last => simp only [hloop, Bool.false_eq_true] at hy
      | cast i => exact ⟨i,hy,rfl⟩
  have hdA : A.card = d := by rw [← Finset.card_map (f := (Fin.succEmb k).trans p), hA, hdeg]
  have hdB : B.card = d := by rw [← Finset.card_map (f := Fin.castSuccEmb.trans p), hB, hdeg]
  have hd : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i ha hb
    obtain ⟨q,hq,hqclose⟩ := close_path hsym p hp i (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
    have hSurj : Function.Surjective (fun j : Fin (k + 1) => q j) := by
      intro y
      by_contra! hy
      obtain ⟨z,i,hz,he⟩ := connected_cross hsym hconn q y (fun j h => hy j h.symm)
      exact hmax (rotate_prepend q hq hqclose i z hz he)
    have hqcard := Fintype.card_le_of_surjective q hSurj
    have hne : ¬ Function.Surjective (fun j : Fin (k + 1) => p j) := fun h => by
      obtain ⟨j,hj⟩ := h x
      exact hx j hj.symm
    have le := Fintype.card_lt_of_injective_not_surjective p p.injective hne
    simp only [Fintype.card_fin] at hqcard le
    omega
  have hunion : A ∪ B = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint hd,hdA,hdB,Fintype.card_fin]
    have hh := Finset.card_le_univ (A ∪ B)
    rw [Finset.card_union_of_disjoint hd,hdA,hdB,Fintype.card_fin] at hh
    omega
  apply Finset.eq_of_subset_of_card_le _ (by simp only [hdeg, le_refl])
  intro y hy
  have he : adj x y = true := (Finset.mem_filter.mp hy).2
  have hInjective : Function.Injective (Fin.cases x p) := by
    intro a b hab
    induction a using Fin.cases with
    | zero =>
      induction b using Fin.cases with
      | zero => rfl
      | succ b => exact (hx b hab).elim
    | succ a =>
      induction b using Fin.cases with
      | zero => exact (hx a hab.symm).elim
      | succ b => exact congrArg Fin.succ (p.injective hab)
  have hyPath : ∃ i, p i = y := by
    have hSurj : Function.Surjective (Fin.cases x p) := by
      subst n
      exact Finite.injective_iff_surjective.mp hInjective
    obtain ⟨j,hj⟩ := hSurj y
    induction j using Fin.cases with
    | zero =>
      change x = y at hj
      subst y
      rw [hloop] at he
      contradiction
    | succ j => exact ⟨j,hj⟩
  obtain ⟨j,rfl⟩ := hyPath
  induction j using Fin.cases with
  | zero =>
    obtain ⟨i,hi⟩ := hin p hp ((hsym _ _).trans he)
    exact (hx i hi.symm).elim
  | succ i =>
    have hi : i ∈ A ∨ i ∈ B := by
      have hm : i ∈ A ∪ B := hunion.symm ▸ Finset.mem_univ _
      exact Finset.mem_union.mp hm
    rcases hi with ha | hb
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2⟩
    · obtain ⟨q,hq,hend,himage⟩ := rotate_end hsym p hp i (Finset.mem_filter.mp hb).2
      have hne : ∀ j, x ≠ q j := fun j h => by
        obtain ⟨a,ha⟩ := himage j
        exact hx a (h.trans ha)
      obtain ⟨j,hj⟩ := hinLast q hq (by rw [hend,hsym]; exact he)
      exact (hne j hj.symm).elim

theorem regular_near_half_has_path {n d : ℕ} {adj : Fin n → Fin n → Bool}
    (hn : 1 ≤ n) (hloop : ∀ a, adj a a = false) (hsym : ∀ a b, adj a b = adj b a)
    (hconn : ∀ a b, Relation.ReflTransGen (fun a b => adj a b = true) a b)
    (hdeg : ∀ a, (nbr adj a).card = d) (hdn : n ≤ 2 * d + 2) :
    LovaszVtHamiltonianDag.Specs.HasHamiltonianPathPerm n adj := by
  classical
  have hOne : HasPath adj 1 := by
    refine ⟨⟨fun _ => ⟨0, by omega⟩, fun a b _ => Subsingleton.elim a b⟩, ?_⟩
    intro i j hij
    have hi := i.isLt
    have hj := j.isLt
    omega
  have hpos : 1 ≤ Nat.findGreatest (HasPath adj) n := Nat.le_findGreatest hn hOne
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Nat.findGreatest (HasPath adj) n ≠ 0)
  change Nat.findGreatest (HasPath adj) n = k + 1 at hk
  have hkn : k + 1 ≤ n := by rw [← hk]; exact Nat.findGreatest_le n
  have hm : HasPath adj (k + 1) := hk ▸ Nat.findGreatest_spec hn hOne
  obtain ⟨p, hp⟩ := hm
  have hfull : k + 1 = n := by
    by_contra! h
    have hlt : k + 1 < n := lt_of_le_of_ne hkn h
    have hmax : ¬ HasPath adj (k + 2) := fun h' => by
      have hb := Nat.le_findGreatest (P := HasPath adj) (show k + 2 ≤ n by omega) h'
      omega
    have hfirst (x : Fin n) (hx : adj (p 0) x = true) : ∃ i, p i = x := by
      by_contra! h'
      exact hmax (prepend p hp x (fun i => Ne.symm (h' i)) ((hsym x (p 0)).trans hx))
    have hlast (x : Fin n) (hx : adj (p (Fin.last k)) x = true) : ∃ i, p i = x := by
      by_contra! h'
      exact hmax (prepend (Fin.revPerm.toEmbedding.trans p) (reverse_along hsym p hp) x
        (fun i => Ne.symm (h' i.rev)) ((hsym x (p (Fin.last k))).trans hx))
    obtain ⟨x,hx⟩ : ∃ x : Fin n, ∀ i, x ≠ p i := by
      by_contra! hall
      have hsurj : Function.Surjective p := fun x => by
        obtain ⟨i,hi⟩ := hall x
        exact ⟨i,hi.symm⟩
      have := Fintype.card_le_of_surjective p hsurj
      simp only [Fintype.card_fin] at this
      omega
    have hSize : n = k + 2 := by
      by_contra hne
      have hkdeg : k < 2*d := by omega
      obtain ⟨a,ha,hb⟩ := find_indices_of_lt hloop hdeg hkdeg p hfirst hlast
      obtain ⟨q,hq,hqclose⟩ := close_path hsym p hp a ha hb
      obtain ⟨y,hy⟩ : ∃ y : Fin n, ∀ i, y ≠ q i := by
        by_contra! hall
        have hs : Function.Surjective q := fun x => by
          obtain ⟨i,hi⟩ := hall x
          exact ⟨i,hi.symm⟩
        have := Fintype.card_le_of_surjective q hs
        simp only [Fintype.card_fin] at this
        omega
      obtain ⟨z,i,hz,he⟩ := connected_cross hsym hconn q y hy
      exact hmax (rotate_prepend q hq hqclose i z hz he)
    have hkd : k ≤ 2*d := by omega
    have hstart := endpoint_twins hloop hsym hconn hdeg hkd hSize hmax p hp x hx
    obtain ⟨y,i,hy,he⟩ := connected_cross hsym hconn p x hx
    have hStartY : y = x := by
      have hsurj : Function.Surjective (Fin.cases x p) := by
        subst n
        apply Finite.injective_iff_surjective.mp
        intro a b hab
        induction a using Fin.cases with
        | zero =>
          induction b using Fin.cases with
          | zero => rfl
          | succ b => exact (hx b hab).elim
        | succ a =>
          induction b using Fin.cases with
          | zero => exact (hx a hab.symm).elim
          | succ b => exact congrArg Fin.succ (p.injective hab)
      obtain ⟨j,hj⟩ := hsurj y
      induction j using Fin.cases with
      | zero => exact hj.symm
      | succ j => exact (hy j hj.symm).elim
    subst y
    let w := p i
    have hw : w ∈ nbr adj x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
    let A := Finset.univ.filter (fun j : Fin k => adj (p (Fin.last k)) (p j.castSucc) = true)
    have hA : A.map (Fin.castSuccEmb.trans p) = nbr adj (p (Fin.last k)) := by
      ext z
      simp only [A, nbr, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j,hj,rfl⟩
        exact hj
      · intro hz
        obtain ⟨j,rfl⟩ := hlast z hz
        induction j using Fin.lastCases with
        | last => simp only [hloop,Bool.false_eq_true] at hz
        | cast j => exact ⟨j,hz,rfl⟩
    have hdA : A.card = d := by rw [← Finset.card_map (f := Fin.castSuccEmb.trans p), hA, hdeg]
    let emb := (Fin.succEmb k).trans p
    have hnot : p 0 ∉ A.map emb := by
      intro hz
      obtain ⟨j,_,hj⟩ := Finset.mem_map.mp hz
      have hc : j.succ = 0 := p.injective hj
      exact Fin.succ_ne_zero j hc
    have hsubset : insert (p 0) (A.map emb) ⊆ nbr adj w := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · have hw' := hstart ▸ hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hsym _ _).trans (Finset.mem_filter.mp hw').2⟩
      · obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hz
        obtain ⟨q,hq,heq,himage⟩ := rotate_end hsym p hp j (Finset.mem_filter.mp hj).2
        let rev := Fin.revPerm.toEmbedding.trans q
        have hxq : ∀ i, x ≠ rev i := fun i h => by
          obtain ⟨j,hj⟩ := himage i.rev
          exact hx j (h.trans hj)
        have htwin := endpoint_twins hloop hsym hconn hdeg hkd hSize hmax rev (reverse_along hsym q hq) x hxq
        have hrev : rev 0 = p j.succ := by
          change q ((0 : Fin (k + 1)).rev) = _
          rw [show (0 : Fin (k + 1)).rev = Fin.last k by apply Fin.ext; simp, heq]
        rw [hrev] at htwin
        have hed := (Finset.mem_filter.mp (htwin ▸ hw)).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hsym _ _).trans hed⟩
    have hle := Finset.card_le_card hsubset
    rw [Finset.card_insert_of_notMem hnot, Finset.card_map,hdA,hdeg] at hle
    omega
  subst n
  exact ⟨Equiv.ofBijective p ⟨p.injective, Finite.injective_iff_surjective.mp p.injective⟩, hp⟩


end LovaszVtHamiltonianDag.RegularityAndDiracHalfDegreeVtEliminator




namespace LovaszVtHamiltonianDag.PrimeOrderCirculantLovaszVtEliminator

open Specs

private def automorphisms {n : ℕ} (adj : Fin n → Fin n → Bool) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := { e | ∀ u v, adj u v = adj (e u) (e v) }
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro a b ha hb u v
    exact (hb u v).trans (ha (b u) (b v))
  inv_mem' := by
    intro e he u v
    simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] using
      (he (e.symm u) (e.symm v)).symm

private theorem cycles_everywhere {n : ℕ} (e : Equiv.Perm (Fin n)) (hc : e.IsCycle)
    (ho : orderOf e = n) : e.IsCycleOn (↑(Finset.univ : Finset (Fin n))) := by
  have hs : e.support = Finset.univ := Finset.eq_univ_of_card e.support (by
    rw [← hc.orderOf, ho, Fintype.card_fin])
  have he : {x | e x ≠ x} = ↑(Finset.univ : Finset (Fin n)) := by
    rw [← hs]
    ext x
    exact Equiv.Perm.mem_support.symm
  exact he ▸ hc.isCycleOn

theorem prime_order_turner_vt_ok : PrimeOrderCirculantLovaszVtEliminatorSpec := by
  classical
  intro n adj hn hloop _ hreach htrans
  let A := automorphisms adj
  letI : Fact n.Prime := ⟨hn⟩
  let a₀ : Fin n := ⟨0, by have := hn.two_le; omega⟩
  let a₁ : Fin n := ⟨1, by have := hn.two_le; omega⟩
  obtain ⟨u, v, huv⟩ : ∃ u v, adj u v = true := by
    by_contra! h
    have ha : ∀ b : Fin n, Relation.ReflTransGen (fun a b => adj a b = true) a₀ b → a₀ = b := by
      intro b hb
      induction hb with
      | refl => rfl
      | tail _ hstep ih => exact (h _ _ hstep).elim
    have h01 := congrArg Fin.val (ha a₁ (hreach a₀ a₁))
    contradiction
  have hneq : u ≠ v := by rintro rfl; simp [hloop u] at huv
  have horbit : MulAction.orbit A u = Set.univ := by
    apply Set.eq_univ_of_forall
    intro v
    obtain ⟨p, hp, hp'⟩ := htrans u v
    exact ⟨⟨p, hp'⟩, hp⟩
  have hO : Fintype.card (MulAction.orbit A u) = n := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, horbit, Set.ncard_univ]
    exact Nat.card_fin n
  have hprod := MulAction.card_orbit_mul_card_stabilizer_eq_card_group A u
  have hdvd : n ∣ Fintype.card A := ⟨_, by simpa only [hO] using hprod.symm⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card (G := A) n hdvd
  let e : Equiv.Perm (Fin n) := x.val
  have ho : orderOf e = n := (Subgroup.orderOf_coe x).trans hx
  have hc : e.IsCycle := Equiv.Perm.isCycle_of_prime_order' (by simpa only [ho] using hn) (by
    rw [Fintype.card_fin, ho]
    have := hn.two_le
    omega)
  obtain ⟨r, hr, hruv⟩ := (cycles_everywhere e hc ho).exists_pow_eq
    (Finset.mem_univ u) (Finset.mem_univ v)
  rw [Finset.card_univ, Fintype.card_fin] at hr
  have hr0 : 0 < r := by
    by_contra! h
    have hrz : r = 0 := by omega
    subst r
    exact hneq (by simpa using hruv)
  let y : A := x ^ r
  let f : Equiv.Perm (Fin n) := y.val
  have hef : f = e ^ r := rfl
  have hf : f.IsCycle := hef ▸ hc.isCycle_pow_pos_of_lt_prime_order (by simpa only [ho] using hn) r hr0 (by simpa only [ho] using hr)
  have hfo : orderOf f = n := by
    rw [hf.orderOf, hef, hc.support_pow_of_pos_of_lt_orderOf hr0 (by simpa only [ho] using hr), ← hc.orderOf]
    exact ho
  have hcyc := cycles_everywhere f hf hfo
  let p (i : Fin n) : Fin n := (f ^ i.val) u
  have hpi : Function.Injective p := by
    intro i j he
    apply Fin.ext
    have hi : i.val < (Finset.univ : Finset (Fin n)).card := by simp
    have hj : j.val < (Finset.univ : Finset (Fin n)).card := by simp
    exact hcyc.injOn_pow_apply (Finset.mem_univ u) hi hj he
  refine ⟨Equiv.ofBijective p ⟨hpi, Finite.surjective_of_injective hpi⟩, ?_⟩
  intro i j hij
  change adj ((f ^ i.val) u) ((f ^ j.val) u) = true
  have hfu : f u = v := by rwa [hef]
  rw [← hij, pow_succ, Equiv.Perm.mul_apply, hfu]
  exact ((y ^ i.val).property u v).symm.trans huv



end LovaszVtHamiltonianDag.PrimeOrderCirculantLovaszVtEliminator

namespace SmallOrderReduction
open LovaszVtHamiltonianDag.Specs
open LovaszVtHamiltonianDag.RegularityAndDiracHalfDegreeVtEliminator

abbrev CubicTen : Prop :=
  ∀ adj : Fin 10 → Fin 10 → Bool,
    (∀ a, adj a a = false) → (∀ a b, adj a b = adj b a) →
    (∀ a, (Finset.univ.filter (fun b => adj a b = true)).card = 3) →
    (∀ a b, Relation.ReflTransGen (fun a b => adj a b = true) a b) →
    (∀ x y, ∃ φ : Equiv.Perm (Fin 10), φ x = y ∧ ∀ a b, adj a b = adj (φ a) (φ b)) →
    HasHamiltonianPathPerm 10 adj

theorem small_of_cubic_ten (hcubic : CubicTen) :
    SmallOrdersUpToElevenLovaszVtShardSpec := by
  intro n adj hn hcap loop sym conn transitive
  classical
  let d := (Finset.univ.filter (fun v => adj (⟨0,by omega⟩ : Fin n) v = true)).card
  let N (u : Fin n) := Finset.univ.filter (fun v => adj u v = true)
  have hd (u : Fin n) : (N u).card = d := by
    obtain ⟨e,he0,he⟩ := transitive (⟨0,by omega⟩ : Fin n) u
    have hs : (N (⟨0,by omega⟩ : Fin n)).map e.toEmbedding = N u := by
      ext w
      simp only [N,Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and,Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨v,hv,rfl⟩
        rwa [← he0,← he]
      · intro hw
        refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
        rw [he,he0,e.apply_symm_apply]
        exact hw
    rw [← hs,Finset.card_map]
  have hpar : (n * d) % 2 = 0 := by
    let G : SimpleGraph (Fin n) :=
      { Adj := fun a b => adj a b = true
        symm := ⟨fun a b h => (sym b a).trans h⟩
        loopless := ⟨fun a h => (Bool.false_ne_true ((loop a).symm.trans h)).elim⟩ }
    have hg (u : Fin n) : G.neighborFinset u = N u := by
      ext v
      simp only [SimpleGraph.mem_neighborFinset,N,Finset.mem_filter,Finset.mem_univ,true_and]
      rfl
    have hs := G.sum_degrees_eq_twice_card_edges
    simp only [SimpleGraph.degree,hg,hd,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hs
    omega
  by_cases hsmall : d ≤ 2
  · exact max_degree_two_has_path hn sym conn (fun a => (hd a).trans_le hsmall)
  by_cases hnear : n ≤ 2*d+2
  · exact regular_near_half_has_path hn loop sym conn hd hnear
  by_cases hp : Nat.Prime n
  · exact LovaszVtHamiltonianDag.PrimeOrderCirculantLovaszVtEliminator.prime_order_turner_vt_ok n adj hp loop sym conn transitive
  have hn' : n = 10 := by
    have hlarge : 9 ≤ n := by omega
    by_cases h9 : n = 9
    · exfalso
      have h3 : d = 3 := by omega
      rw [h9,h3] at hpar
      omega
    by_cases h11 : n = 11
    · exact (hp (h11.symm ▸ (by decide : Nat.Prime 11))).elim
    omega
  subst n
  have h3 : d = 3 := by omega
  exact hcubic adj loop sym (fun a => (hd a).trans h3) conn transitive

end SmallOrderReduction



namespace LovaszVtHamiltonianDag.SmallOrdersUpToElevenLovaszVtShard

theorem small_le11_lovasz_vt_ok : Specs.SmallOrdersUpToElevenLovaszVtShardSpec :=
  SmallOrderReduction.small_of_cubic_ten FiveOrbit.cubic_vertex_transitive_ten_has_path

end LovaszVtHamiltonianDag.SmallOrdersUpToElevenLovaszVtShard
