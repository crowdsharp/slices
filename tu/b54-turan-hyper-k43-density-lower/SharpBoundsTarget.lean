import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

namespace Turan344

abbrev V (m : ℕ) := Fin 3 × Fin m
abbrev Pairs (m : ℕ) := ↥((Finset.univ : Finset (Fin m)).powersetCard 2)
abbrev Code (m : ℕ) := (Fin m × Fin m × Fin m) ⊕ (Fin 3 × Pairs m × Fin m)

def partEmb {m : ℕ} (p : Fin 3) : Fin m ↪ V m :=
  ⟨fun a => (p, a), fun _ _ h => congrArg Prod.snd h⟩

def fiber {m : ℕ} (p : Fin 3) (e : Finset (V m)) : Finset (Fin m) :=
  (e.filter (fun a => a.1 = p)).image Prod.snd

@[simp] theorem mem_fiber {m : ℕ} {p : Fin 3} {e : Finset (V m)} {x : Fin m} :
    x ∈ fiber p e ↔ (p, x) ∈ e := by
  simp only [fiber, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨hab, rfl⟩, rfl⟩
    exact hab
  · intro hx
    exact ⟨(p, x), ⟨hx, rfl⟩, rfl⟩

def next (p : Fin 3) := p + 1

theorem next_ne (p : Fin 3) : next p ≠ p := by
  fin_cases p <;> decide

def tr {m : ℕ} (a b c : Fin m) : Finset (V m) :=
  {(0, a), (1, b), (2, c)}

def orEdge {m : ℕ} (p : Fin 3) (q : Pairs m) (a : Fin m) : Finset (V m) :=
  insert (next p, a) (q.1.map (partEmb p))

def decode {m : ℕ} : Code m → Finset (V m)
  | .inl (a, b, c) => tr a b c
  | .inr (p, q, a) => orEdge p q a

def sig {m : ℕ} (e : Finset (V m)) : Multiset (Fin 3) :=
  e.val.map Prod.fst

def pat (a b c : Fin 3) : Multiset (Fin 3) := ([a, b, c] : List (Fin 3))

theorem sig_tri {m : ℕ} {x y z : V m} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    sig {x, y, z} = pat x.1 y.1 z.1 := by
  rw [sig, Finset.insert_val, Multiset.ndinsert_of_notMem, Finset.insert_val,
    Multiset.ndinsert_of_notMem]
  · rfl
  · simpa
  · simpa [hxy, hxz]

theorem orient_sig {m : ℕ} (p : Fin 3) (q : Pairs m) (a : Fin m) :
    sig (orEdge p q a) = pat (next p) p p := by
  obtain ⟨b, c, hbc, hq⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp q.2).2
  have hE : orEdge p q a = {(next p, a), (p, b), (p, c)} := by
    rw [orEdge, hq, Finset.map_insert, Finset.map_singleton]
    rfl
  rw [hE]
  exact sig_tri (fun h => next_ne p (congrArg Prod.fst h))
    (fun h => next_ne p (congrArg Prod.fst h)) (fun h => hbc (congrArg Prod.snd h))

theorem trans_sig {m : ℕ} (a b c : Fin m) : sig (tr a b c) = pat 0 1 2 := by
  exact sig_tri (fun h => (by decide : (0 : Fin 3) ≠ 1) (congrArg Prod.fst h))
    (fun h => (by decide : (0 : Fin 3) ≠ 2) (congrArg Prod.fst h))
    (fun h => (by decide : (1 : Fin 3) ≠ 2) (congrArg Prod.fst h))

theorem trans_fibers {m : ℕ} (a b c : Fin m) :
    fiber 0 (tr a b c) = {a} ∧ fiber 1 (tr a b c) = {b} ∧ fiber 2 (tr a b c) = {c} := by
  refine ⟨?_, ?_, ?_⟩ <;> ext x <;> simp [tr]

theorem orient_fibers {m : ℕ} (p : Fin 3) (q : Pairs m) (a : Fin m) :
    fiber p (orEdge p q a) = q.1 ∧ fiber (next p) (orEdge p q a) = {a} := by
  have hmap (i : Fin 3) (x : Fin m) :
      (i, x) ∈ q.1.map (partEmb p) ↔ i = p ∧ x ∈ q.1 := by
    rw [Finset.mem_map]
    change (∃ z, z ∈ q.1 ∧ (p, z) = (i, x)) ↔ _
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨z, hz, rfl, rfl⟩
      exact ⟨rfl, hz⟩
    · rintro ⟨rfl, hx⟩
      exact ⟨x, hx, rfl, rfl⟩
  refine ⟨?_, ?_⟩ <;> ext x <;>
    simp [orEdge, hmap, next_ne p, Ne.symm (next_ne p)]

theorem noMix (p : Fin 3) : pat 0 1 2 ≠ pat (next p) p p := by
  fin_cases p <;> decide +kernel

theorem orientUnique (p q : Fin 3) :
    pat (next p) p p = pat (next q) q q → p = q := by
  fin_cases p <;> fin_cases q <;> decide +kernel

theorem decode_inj (m : ℕ) : Function.Injective (@decode m) := by
  rintro (⟨a,b,c⟩ | ⟨p,q,a⟩) (⟨x,y,z⟩ | ⟨r,s,t⟩) he
  · change tr a b c = tr x y z at he
    have h := trans_fibers x y z
    rw [← he, (trans_fibers a b c).1, (trans_fibers a b c).2.1, (trans_fibers a b c).2.2] at h
    simpa only [Finset.singleton_inj, Sum.inl.injEq, Prod.mk.injEq] using h
  · change tr a b c = orEdge r s t at he
    exact (noMix r ((trans_sig a b c).symm.trans ((congrArg sig he).trans (orient_sig r s t)))).elim
  · change orEdge p q a = tr x y z at he
    exact (noMix p ((trans_sig x y z).symm.trans ((congrArg sig he.symm).trans (orient_sig p q a)))).elim
  · change orEdge p q a = orEdge r s t at he
    have hr := orientUnique p r ((orient_sig p q a).symm.trans
      ((congrArg sig he).trans (orient_sig r s t)))
    subst r
    have hf := orient_fibers p s t
    rw [← he, (orient_fibers p q a).1, (orient_fibers p q a).2] at hf
    exact congrArg Sum.inr (Prod.ext rfl (Prod.ext (Subtype.ext hf.1) (Finset.singleton_inj.mp hf.2)))

theorem size {m : ℕ} (k : Code m) : (decode k).card = 3 := by
  rcases k with ⟨a,b,c⟩ | ⟨p,q,a⟩
  · refine Finset.card_eq_three.mpr ⟨(0,a), (1,b), (2,c), ?_, ?_, ?_, rfl⟩
    · exact fun h => (by decide : (0 : Fin 3) ≠ 1) (congrArg Prod.fst h)
    · exact fun h => (by decide : (0 : Fin 3) ≠ 2) (congrArg Prod.fst h)
    · exact fun h => (by decide : (1 : Fin 3) ≠ 2) (congrArg Prod.fst h)
  · change (orEdge p q a).card = 3
    rw [orEdge, Finset.card_insert_of_notMem, Finset.card_map, (Finset.mem_powersetCard.mp q.2).2]
    intro h
    obtain ⟨z, _, hz⟩ := Finset.mem_map.mp h
    exact next_ne p (congrArg Prod.fst hz).symm

def good (s : Multiset (Fin 3)) : Prop :=
  s = pat 0 1 2 ∨ ∃ p : Fin 3, s = pat (next p) p p

theorem decode_good {m : ℕ} (k : Code m) : good (sig (decode k)) := by
  rcases k with ⟨a,b,c⟩ | ⟨p,q,a⟩
  · exact Or.inl (trans_sig a b c)
  · exact Or.inr ⟨p, orient_sig p q a⟩

theorem noQuad (a b c d : Fin 3) :
    ¬ (good (pat a b c) ∧ good (pat a b d) ∧ good (pat a c d) ∧ good (pat b c d)) := by
  unfold good
  revert b c d
  fin_cases a <;> decide +kernel

def edges (m : ℕ) : Finset (Finset (V m)) :=
  Finset.univ.image decode

theorem noClique (m : ℕ) :
    ¬ ∃ Q : Finset (V m), Q.card = 4 ∧ ∀ e, e ⊆ Q → e.card = 3 → e ∈ edges m := by
  rintro ⟨Q, hQ, hall⟩
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,rfl⟩ := Finset.card_eq_four.mp hQ
  have htri (x y z : V m) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
      (hsub : {x,y,z} ⊆ ({a,b,c,d} : Finset (V m))) : good (pat x.1 y.1 z.1) := by
    have h := hall {x,y,z} hsub (Finset.card_eq_three.mpr ⟨x,y,z,hxy,hxz,hyz,rfl⟩)
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h
    rw [← sig_tri hxy hxz hyz, ← hk]
    exact decode_good k
  exact noQuad a.1 b.1 c.1 d.1 ⟨htri a b c hab hac hbc (by simp),
    htri a b d hab had hbd (by simp), htri a c d hac had hcd (by simp),
    htri b c d hbc hbd hcd (by simp)⟩

theorem count (m : ℕ) : (edges m).card = m*m*m + 3*m.choose 2*m := by
  rw [edges, Finset.card_image_of_injective _ (decode_inj m), Finset.card_univ]
  simp [Code, Pairs, Finset.card_powersetCard, mul_assoc]

end Turan344

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under tu/b54-turan-hyper-k43-density-lower/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Turán's `K_4^(3)` Asymptotic Density Lower Bound (`C = 5/9`):
    for every `m ≥ 1`, there exists a `K_4^(3)`-free 3-graph on `3 m` vertices with at least
    `C · (3 m)^3 / 6 - 3 m^2` triples. -/
def target_pred (C : ℝ) : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    ∃ H : Finset (Finset (Fin (3 * m))),
      (∀ e ∈ H, e.card = 3) ∧
      (¬ ∃ Q : Finset (Fin (3 * m)), Q.card = 4 ∧ ∀ e, e ⊆ Q → e.card = 3 → e ∈ H) ∧
      C * ((3 * m : ℝ) ^ 3 / 6) - 3 * (m : ℝ) ^ 2 ≤ (H.card : ℝ)

theorem target_bound : target_pred (5/9) := by
  classical
  intro m hm
  let f : Turan344.V m ≃ Fin (3 * m) := finProdFinEquiv
  let g : Finset (Turan344.V m) ↪ Finset (Fin (3 * m)) :=
    ⟨Finset.map f.toEmbedding, Finset.map_injective _⟩
  refine ⟨(Turan344.edges m).map g, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp he'
    exact (Finset.card_map _).trans (Turan344.size k)
  · rintro ⟨Q, hQ, hall⟩
    let Q' := Q.map f.symm.toEmbedding
    refine Turan344.noClique m ⟨Q', (Finset.card_map _).trans hQ, ?_⟩
    intro e he hc
    have hg : g e ∈ (Turan344.edges m).map g := hall (g e) (by
      intro z hz
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hz
      obtain ⟨b, hb, hab⟩ := Finset.mem_map.mp (he ha)
      change f.symm b = a at hab
      simpa [← hab] using hb) ((Finset.card_map _).trans hc)
    obtain ⟨e', he', heq⟩ := Finset.mem_map.mp hg
    exact g.injective heq ▸ he'
  · rw [Finset.card_map, Turan344.count]
    have hc : 2 * m.choose 2 = m * (m - 1) := by
      rw [Nat.choose_two_right]
      have he : (m * (m - 1)) % 2 = 0 := by
        rw [Nat.mul_mod]
        have hodd : (m - 1) % 2 = 0 ∨ m % 2 = 0 := by omega
        rcases hodd with h | h <;> simp [h]
      omega
    have ha : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel hm
    have hr : (m : ℝ) - 1 = ((m - 1 : ℕ) : ℝ) := by linarith
    have hcr : 2 * (m.choose 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
      rw [hr]
      exact_mod_cast hc
    push_cast
    have hk := congrArg (fun x : ℝ => x * (m : ℝ)) hcr
    have hnon : 0 ≤ (m : ℝ) ^ 2 := sq_nonneg _
    nlinarith

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
