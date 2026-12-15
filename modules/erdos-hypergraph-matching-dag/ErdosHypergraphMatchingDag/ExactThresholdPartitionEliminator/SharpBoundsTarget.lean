import ErdosHypergraphMatchingDag.Specs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.Perm

open scoped Classical

namespace ErdosHypergraphMatchingDag.ExactThresholdPartitionEliminator

open ErdosHypergraphMatchingDag.Specs

private theorem threshold_of_balanced_partitions
    {A : Type*} [Fintype A] {k s c : ℕ} (hk : 2 ≤ k) (hc : 0 < c)
    (F : Finset (Finset (Fin (k * (s + 1))))) (hF : ∀ e ∈ F, e.card = k)
    (hM : ¬ hasMatchingSize F (s + 1))
    (B : A → Fin (s + 1) → Finset (Fin (k * (s + 1))))
    (hsize : ∀ a i, (B a i).card = k)
    (hdisj : ∀ a i j, i ≠ j → Disjoint (B a i) (B a j))
    (hbal : ∀ e, e.card = k →
      ((Finset.univ : Finset (A × Fin (s + 1))).filter (fun t => B t.1 t.2 = e)).card = c) :
    F.card ≤ Nat.choose (k * (s + 1) - 1) k := by
  classical
  let n := k * (s + 1)
  let U : Finset (Finset (Fin n)) := Finset.univ.powersetCard k
  have hcardU : U.card = Nat.choose n k := by simp [U, Finset.card_powersetCard]
  have hU : ∀ e ∈ U, (e : Finset (Fin n)).card = k :=
    fun _ he => (Finset.mem_powersetCard.mp he).2
  have hfiber (G : Finset (Finset (Fin n))) (hG : ∀ e ∈ G, e.card = k) :
      ((Finset.univ : Finset (A × Fin (s + 1))).filter (fun t => B t.1 t.2 ∈ G)).card =
        G.card * c := by
    rw [← Finset.sum_card_fiberwise_eq_card_filter _ _ (fun t : A × Fin (s + 1) => B t.1 t.2)]
    calc
      _ = ∑ _ ∈ G, c := Finset.sum_congr rfl (fun e he => hbal e (hG e he))
      _ = G.card * c := by simp
  have all : Fintype.card A * (s + 1) = Nat.choose n k * c := by
    have h := hfiber U hU
    have huniv : ∀ t : A × Fin (s + 1), B t.1 t.2 ∈ U := by
      intro t
      simp [U, hsize]
    simpa [huniv, hcardU] using h
  have per (a : A) : ((Finset.univ : Finset (Fin (s + 1))).filter (fun i => B a i ∈ F)).card ≤ s := by
    have hi : Function.Injective (B a) := by
      intro i j h
      by_contra hne
      have hh := hdisj a i j hne
      have hpos : 0 < (B a j).card := by rw [hsize]; omega
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
      exact Finset.disjoint_left.mp hh (h.symm ▸ hv) hv
    have hmissing : ∃ i, B a i ∉ F := by
      by_contra hno
      push Not at hno
      apply hM
      refine ⟨Finset.univ.image (B a), ?_, ?_, ?_⟩
      · intro e he
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
        exact hno i
      · rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]
      · intro e he f hf hne
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hf
        exact hdisj a i j (fun h => hne (congrArg (B a) h))
    obtain ⟨i, hi⟩ := hmissing
    have hsub : ((Finset.univ : Finset (Fin (s + 1))).filter (fun j => B a j ∈ F)) ⊂ Finset.univ := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
      intro h
      apply hi
      have hm : i ∈ (Finset.univ : Finset (Fin (s + 1))).filter (fun j => B a j ∈ F) := by rw [h]; exact Finset.mem_univ _
      exact (Finset.mem_filter.mp hm).2
    have h := Finset.card_lt_card hsub
    rw [Finset.card_univ, Fintype.card_fin] at h
    omega
  have maxhit : F.card * c ≤ Fintype.card A * s := by
    rw [← hfiber F hF]
    calc
      _ = ∑ t : A × Fin (s + 1), if B t.1 t.2 ∈ F then 1 else 0 :=
        (Finset.sum_boole (R := ℕ) _ _).symm
      _ = ∑ a : A, ∑ i : Fin (s + 1), if B a i ∈ F then 1 else 0 := by
        rw [← Finset.univ_product_univ, Finset.sum_product]
      _ = ∑ a : A, ((Finset.univ : Finset (Fin (s + 1))).filter (fun i => B a i ∈ F)).card := by
        apply Finset.sum_congr rfl
        intro a _
        exact Finset.sum_boole (R := ℕ) _ _
      _ ≤ ∑ _ : A, s := Finset.sum_le_sum (fun a _ => per a)
      _ = _ := by simp
  have nk : n = n - 1 + 1 := by
    have hpos : 0 < n := Nat.mul_pos (by omega) (by omega)
    omega
  have nnk : n - k = k * s := by dsimp [n]; rw [Nat.mul_succ, Nat.add_sub_cancel]
  have identity : (n - 1).choose k * (s+1) = n.choose k * s := by
    have H := Nat.choose_mul_succ_eq (n - 1) k
    rw [← nk, nnk] at H
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < k)
    calc
      _ = (n - 1).choose k * n := by dsimp [n]; ring
      _ = n.choose k * (k * s) := H
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_right (c := c * (s+1)) _ (Nat.mul_pos hc (by omega))
  calc
    F.card * (c * (s+1)) = (F.card*c)*(s+1) := by ring
    _ ≤ (Fintype.card A*s)*(s+1) := Nat.mul_le_mul_right _ maxhit
    _ = (Fintype.card A * (s+1))*s := by ring
    _ = (n.choose k * c)*s := by rw [all]
    _ = (n.choose k * s)*c := by ring
    _ = (n-1).choose k * (c * (s+1)) := by rw [← identity]; ring

private theorem map_finset_by_perm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S T : Finset ι} (h : S.card = T.card) :
    ∃ p : Equiv.Perm ι, S.map p.toEmbedding = T := by
  classical
  obtain ⟨e⟩ : Nonempty (S ≃ T) := Fintype.card_eq.mp (by simpa using h)
  refine ⟨e.extendSubtype, ?_⟩
  ext x
  rw [Finset.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact e.extendSubtype_mem y hy
  · intro hx
    let y := e.symm ⟨x, hx⟩
    refine ⟨y, y.property, ?_⟩
    change e.extendSubtype y = x
    rw [e.extendSubtype_apply_of_mem _ y.property]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)

private theorem perm_blocks {k s : ℕ} :
    ∃ (B : Equiv.Perm (Fin (k * (s + 1))) → Fin (s + 1) → Finset (Fin (k * (s + 1))))
      (c : ℕ), 0 < c ∧
      (∀ a i, (B a i).card = k) ∧
      (∀ a i j, i ≠ j → Disjoint (B a i) (B a j)) ∧
      (∀ e, e.card = k → ((Finset.univ :
        Finset (Equiv.Perm (Fin (k * (s + 1))) × Fin (s + 1))).filter
          (fun t => B t.1 t.2 = e)).card = c) := by
  classical
  let V := Fin (k * (s + 1))
  let P := Equiv.Perm V
  let J := Fin (s+1)
  let f : Fin k × J ≃ V := finProdFinEquiv
  let emb (i : J) : Fin k ↪ V :=
    ⟨fun j => f (j,i), fun x y h => congrArg Prod.fst (f.injective h)⟩
  let B (g : P) (i : J) : Finset V := Finset.univ.map ((emb i).trans g.toEmbedding)
  have hsize (g : P) (i : J) : (B g i).card = k := by simp [B]
  have hdisj (g : P) (i j : J) (h : i ≠ j) : Disjoint (B g i) (B g j) := by
    apply Finset.disjoint_left.mpr
    intro v hv hw
    obtain ⟨x, _, hx⟩ := Finset.mem_map.mp hv
    obtain ⟨y, _, hy⟩ := Finset.mem_map.mp hw
    have hxy : f (x,i) = f (y,j) := g.injective (hx.trans hy.symm)
    exact h (congrArg Prod.snd (f.injective hxy))
  let b := B (Equiv.refl V) (0 : J)
  let hits (S : Finset V) : Finset (P × J) :=
    Finset.univ.filter (fun t => B t.1 t.2 = S)
  refine ⟨B, (hits b).card, ?_, hsize, hdisj, ?_⟩
  · exact Finset.card_pos.mpr ⟨(Equiv.refl V, (0 : J)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  intro T hT
  obtain ⟨q, hq⟩ := map_finset_by_perm ((hsize (Equiv.refl V) 0).trans hT.symm)
  have hm (g p : P) (i : J) : B (g.trans p) i = (B g i).map p.toEmbedding := by
    dsimp only [B]
    rw [Finset.map_map]
    rfl
  have hq' : T.map q.symm.toEmbedding = b := by
    rw [← hq, Finset.map_map]
    simp [b]
  let E : {t : P × J // B t.1 t.2 = b} ≃ {t : P × J // B t.1 t.2 = T} :=
    { toFun := fun x => ⟨(x.val.1.trans q, x.val.2), by
        change B (x.val.1.trans q) x.val.2 = T
        rw [hm, x.property, hq]⟩
      invFun := fun x => ⟨(x.val.1.trans q.symm, x.val.2), by
        change B (x.val.1.trans q.symm) x.val.2 = b
        rw [hm, x.property, hq']⟩
      left_inv := fun x => Subtype.ext (Prod.ext (by ext v; simp) rfl)
      right_inv := fun x => Subtype.ext (Prod.ext (by ext v; simp) rfl) }
  change (hits T).card = (hits b).card
  have H (S : Finset V) : Fintype.card {t : P × J // B t.1 t.2 = S} = (hits S).card :=
    Fintype.subtype_card (hits S) (fun t => by simp [hits])
  rw [← H, ← H]
  exact Fintype.card_congr E.symm
theorem threshold_n_eq_ks1_ok : ErdosHypergraphMatchingDag.Specs.ExactThresholdPartitionEliminatorSpec := by
  intro n k s hk _ hn F hF hM
  subst n
  obtain ⟨B, c, hc, hsize, hdisj, hbal⟩ := perm_blocks (k := k) (s := s)
  exact threshold_of_balanced_partitions hk hc F hF hM B hsize hdisj hbal

end ErdosHypergraphMatchingDag.ExactThresholdPartitionEliminator
