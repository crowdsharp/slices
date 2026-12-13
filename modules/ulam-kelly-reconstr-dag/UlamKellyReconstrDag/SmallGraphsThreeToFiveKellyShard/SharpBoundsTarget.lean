import UlamKellyReconstrDag.Specs
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Bits

namespace UlamKellyReconstrDag.SmallGraphsThreeToFiveKellyShard

open Specs

-- The two card-code moments follow albenweeks's CrowdSharp field note 662.
private def cardCode {n : ℕ} (G : Fin n → Fin n → Bool) (u : Fin n) : ℕ :=
  ∑ a : {x : Fin n // x ≠ u}, 5 ^ (∑ b : {x : Fin n // x ≠ u}, (G a.val b.val).toNat)

private def signature {n : ℕ} (G : Fin n → Fin n → Bool) : ℕ × ℕ :=
  (∑ u : Fin n, cardCode G u, ∑ u : Fin n, (cardCode G u) ^ 2)

private theorem cardCode_eq {n : ℕ} {G H : Fin n → Fin n → Bool} {u v : Fin n}
    (h : CardIso G H u v) : cardCode G u = cardCode H v := by
  obtain ⟨f, h⟩ := h
  unfold cardCode
  refine Fintype.sum_equiv f _ _ (fun a => ?_)
  congr 1
  exact Fintype.sum_equiv f _ _ (fun b => congrArg Bool.toNat (h a b))

private theorem signature_eq {n : ℕ} {G H : Fin n → Fin n → Bool}
    (π : Equiv.Perm (Fin n)) (h : ∀ u, CardIso G H u (π u)) :
    signature G = signature H := by
  apply Prod.ext
  · exact Fintype.sum_equiv π _ _ (fun u => cardCode_eq (h u))
  · exact Fintype.sum_equiv π _ _ (fun u => congrArg (· ^ 2) (cardCode_eq (h u)))

private def edgeSlot (i j : ℕ) := j * (j - 1) / 2 + i

private def edgePairs : Array (ℕ × ℕ) :=
  #[(0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3), (0, 4), (1, 4), (2, 4), (3, 4)]

private def edgeCount (n : ℕ) := n * (n - 1) / 2

private theorem edgeSlot_data :
    ∀ i j : Fin 5, i < j →
      (edgePairs[edgeSlot i.val j.val]?.getD (0, 0)) = (i.val, j.val) ∧
      ∀ n : Fin 6, j.val < n.val → edgeSlot i.val j.val < edgeCount n.val := by
  decide

private def bitsToNat : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | k + 1, bits => Nat.bit (bits 0) (bitsToNat k (fun j => bits (j + 1)))

private theorem bitsToNat_lt (k : ℕ) (bits : ℕ → Bool) : bitsToNat k bits < 2 ^ k := by
  induction k generalizing bits with
  | zero => simp [bitsToNat]
  | succ k ih =>
    have h := Nat.bit_lt_bit (bits 0) false (ih (fun j => bits (j + 1)))
    simpa [bitsToNat, Nat.bit_val, pow_succ, Nat.mul_comm] using h

private theorem bitsToNat_testBit (k j : ℕ) (bits : ℕ → Bool) (h : j < k) :
    (bitsToNat k bits).testBit j = bits j := by
  induction k generalizing j bits with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ k ih =>
    cases j with
    | zero => exact Nat.testBit_bit_zero _ _
    | succ j =>
      simp only [bitsToNat, Nat.testBit_bit_succ]
      exact ih j (fun j => bits (j + 1)) (Nat.lt_of_succ_lt_succ h)

private def readEdge {n : ℕ} (G : Fin n → Fin n → Bool) (i : ℕ) : Bool :=
  let pair := edgePairs[i]?.getD (0, 0)
  if ha : pair.1 < n then
    if hb : pair.2 < n then G ⟨pair.1, ha⟩ ⟨pair.2, hb⟩ else false
  else false

private def graph (n m : ℕ) (i j : Fin n) : Bool :=
  if i < j then m.testBit (edgeSlot i.val j.val)
  else if j < i then m.testBit (edgeSlot j.val i.val)
  else false

private theorem graph_symm (n m : ℕ) (i j : Fin n) : graph n m i j = graph n m j i := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [graph, h, not_lt_of_ge h.le]
  · rfl
  · simp [graph, h, not_lt_of_ge h.le]

private theorem graph_encode {n : ℕ} (hn : n ≤ 5) (G : Fin n → Fin n → Bool)
    (hdiag : ∀ i, G i i = false) (hsym : ∀ i j, G i j = G j i) :
    graph n (bitsToNat (edgeCount n) (readEdge G)) = G := by
  have upper (i j : Fin n) (hij : i < j) :
      graph n (bitsToNat (edgeCount n) (readEdge G)) i j = G i j := by
    have hdata := edgeSlot_data ⟨i.val, lt_of_lt_of_le i.isLt hn⟩
      ⟨j.val, lt_of_lt_of_le j.isLt hn⟩ hij
    rw [graph, ite_eq_left hij, bitsToNat_testBit _ _ _ (hdata.2 ⟨n, Nat.lt_succ_of_le hn⟩ j.isLt)]
    unfold readEdge
    rw [hdata.1]
    simp only [i.isLt, j.isLt, dite_true]
  funext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact upper i j hij
  · simp [graph, hdiag]
  · rw [graph_symm, hsym i j]
    exact upper j i hji

private def permAt (p : ℕ) (i : Fin n) : Fin n :=
  ⟨(p / n ^ i.val) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

private def rowAt (rows : Array (Array (ℕ × ℕ))) (mask : ℕ) : ℕ × ℕ :=
  (rows[mask / 32]?.getD #[])[mask % 32]?.getD (0, 0)

private def rowValid (n : ℕ) (reps : List ℕ) (rows : Array (Array (ℕ × ℕ))) (mask : ℕ) : Bool :=
  let row := rowAt rows mask
  let H := graph n (reps[row.1]?.getD 0)
  let f : Fin n → Fin n := permAt row.2
  (decide (row.1 < reps.length) &&
    (List.finRange n).all (fun i => (List.finRange n).all fun j =>
      decide (f i = f j → i = j) && decide (graph n mask i j = H (f i) (f j)))) &&
    decide (signature (graph n mask) = signature H)

private theorem checked_row {n mask : ℕ} {reps : List ℕ} {rows : Array (Array (ℕ × ℕ))}
    (h : rowValid n reps rows mask = true) :
    ∃ (r : Fin reps.length) (π : Equiv.Perm (Fin n)),
      (∀ i j, graph n mask i j = graph n reps[r.val] (π i) (π j)) ∧
      signature (graph n mask) = signature (graph n reps[r.val]) := by
  let row := rowAt rows mask
  let H := graph n (reps[row.1]?.getD 0)
  let f : Fin n → Fin n := permAt row.2
  change ((decide (row.1 < reps.length) && _) && decide (signature (graph n mask) = signature H)) = true at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have applyRow (i j : Fin n) :=
    h.1.2 i (List.mem_finRange i) j (List.mem_finRange j)
  have hinj : Function.Injective f := fun i j => (applyRow i j).1
  let π : Equiv.Perm (Fin n) := Equiv.ofBijective f hinj.bijective_of_finite
  refine ⟨⟨row.1, h.1.1⟩, π, ?_, ?_⟩
  · intro i j
    have hh := (applyRow i j).2
    change graph n mask i j = H (f i) (f j) at hh
    change graph n mask i j = graph n reps[row.1] (f i) (f j)
    simpa only [H, List.getElem?_eq_getElem h.1.1, Option.getD_some] using hh
  · simpa only [H, List.getElem?_eq_getElem h.1.1, Option.getD_some] using h.2

private theorem classify {n a b : ℕ} {reps : List ℕ} {rows : Array (Array (ℕ × ℕ))}
    (hkeys : (reps.map (fun r => signature (graph n r))).Nodup)
    (ha : rowValid n reps rows a = true) (hb : rowValid n reps rows b = true)
    (heq : signature (graph n a) = signature (graph n b)) :
    ∃ π : Equiv.Perm (Fin n), ∀ i j, graph n a i j = graph n b (π i) (π j) := by
  obtain ⟨ra, pa, hpa, hsa⟩ := checked_row ha
  obtain ⟨rb, pb, hpb, hsb⟩ := checked_row hb
  have hmatch : ra = rb := by
    have hk : (reps.map (fun r => signature (graph n r)))[ra.val]'(by simp) =
        (reps.map (fun r => signature (graph n r)))[rb.val]'(by simp) := by
      simpa only [List.getElem_map] using hsa.symm.trans (heq.trans hsb)
    exact Fin.ext ((List.Nodup.getElem_inj hkeys).mp hk)
  subst rb
  refine ⟨pa.trans pb.symm, fun i j => ?_⟩
  rw [hpa i j, hpb ((pa.trans pb.symm) i) ((pa.trans pb.symm) j)]
  simp



-- Rows are indexed by edge mask and store the representative index and a relabeling.
private def reps3 : List ℕ := [0, 1, 3, 7]

private def rows3 : Array (Array (ℕ × ℕ)) := #[
  #[
    (0, 5), (1, 19), (1, 7), (2, 15), (1, 5), (2, 11), (2, 5), (3, 5)
  ]
]

private theorem keys3 : (reps3.map fun r => signature (graph 3 r)).Nodup := by decide

private theorem check3 (i : ℕ) (hi : i < 2 ^ edgeCount 3) :
    rowValid 3 reps3 rows3 i = true := by
  change i < 8 at hi
  have h0 : (List.range' 0 8).all (rowValid 3 reps3 rows3) = true := rfl
  exact List.all_eq_true.mp h0 i (List.mem_range'_1.mpr (by omega))

private def reps4 : List ℕ := [0, 1, 3, 7, 11, 12, 13, 15, 30, 31, 63]

private def rows4 : Array (Array (ℕ × ℕ)) := #[
  #[
    (0, 27), (1, 177), (1, 141), (2, 216), (1, 135), (2, 210), (2, 198), (3, 198),
    (1, 45), (2, 120), (2, 108), (4, 108), (5, 27), (6, 177), (6, 141), (7, 216),
    (1, 39), (2, 114), (5, 30), (6, 180), (2, 99), (4, 99), (6, 135), (7, 210),
    (2, 54), (3, 54), (6, 45), (7, 120), (6, 39), (7, 114), (8, 27), (9, 177)
  ],
  #[
    (1, 27), (5, 54), (2, 78), (6, 156), (2, 75), (6, 147), (4, 75), (7, 198),
    (2, 30), (6, 57), (3, 30), (7, 108), (6, 27), (8, 39), (7, 78), (9, 141),
    (2, 27), (6, 54), (6, 30), (8, 45), (3, 27), (7, 99), (7, 75), (9, 135),
    (4, 27), (7, 54), (7, 30), (9, 45), (7, 27), (9, 39), (9, 27), (10, 27)
  ]
]

private theorem keys4 : (reps4.map fun r => signature (graph 4 r)).Nodup := by decide

private theorem check4 (i : ℕ) (hi : i < 2 ^ edgeCount 4) :
    rowValid 4 reps4 rows4 i = true := by
  change i < 64 at hi
  have h0 : (List.range' 0 16).all (rowValid 4 reps4 rows4) = true := rfl
  have h16 : (List.range' 16 16).all (rowValid 4 reps4 rows4) = true := rfl
  have h32 : (List.range' 32 16).all (rowValid 4 reps4 rows4) = true := rfl
  have h48 : (List.range' 48 16).all (rowValid 4 reps4 rows4) = true := rfl
  by_cases h : i < 16
  · exact List.all_eq_true.mp h0 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 32
  · exact List.all_eq_true.mp h16 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 48
  · exact List.all_eq_true.mp h32 i (List.mem_range'_1.mpr (by omega))
  exact List.all_eq_true.mp h48 i (List.mem_range'_1.mpr (by omega))

private def reps5 : List ℕ := [0, 1, 3, 7, 11, 12, 13, 15, 30, 31, 63, 75, 76, 77, 79, 86, 87, 94, 95, 116, 117, 119, 127, 222, 223, 235, 236, 237, 239, 254, 255, 507, 511, 1023]

private def rows5 : Array (Array (ℕ × ℕ)) := #[
  #[
    (0, 194), (1, 1726), (1, 1646), (2, 2410), (1, 1634), (2, 2402), (2, 2382), (3, 2382),
    (1, 1346), (2, 2110), (2, 2070), (4, 2690), (5, 2538), (6, 2826), (6, 2766), (7, 2910),
    (1, 1334), (2, 2102), (5, 2542), (6, 2830), (2, 2054), (4, 2678), (6, 2758), (7, 2902),
    (2, 1982), (3, 1982), (6, 2566), (7, 2710), (6, 2558), (7, 2702), (8, 2538), (9, 2826)
  ],
  #[
    (1, 1294), (5, 2582), (2, 2022), (6, 2790), (2, 2014), (6, 2778), (4, 2638), (7, 2882),
    (2, 1922), (6, 2586), (3, 1922), (7, 2690), (6, 2538), (8, 2558), (7, 2642), (9, 2766),
    (2, 1914), (6, 2582), (6, 2542), (8, 2566), (3, 1914), (7, 2678), (7, 2638), (9, 2758),
    (4, 2538), (7, 2582), (7, 2542), (9, 2566), (7, 2538), (9, 2558), (9, 2538), (10, 2538)
  ],
  #[
    (1, 346), (2, 1110), (2, 1070), (4, 1190), (5, 538), (6, 1826), (6, 1766), (7, 2410),
    (2, 970), (4, 990), (4, 970), (11, 970), (12, 2410), (13, 2430), (13, 2410), (14, 2410),
    (5, 238), (6, 1726), (12, 2110), (13, 2230), (12, 1102), (13, 1726), (15, 2426), (16, 2426),
    (6, 1366), (7, 2110), (13, 2110), (14, 2110), (15, 2226), (16, 2226), (17, 2830), (18, 2830)
  ],
  #[
    (5, 198), (12, 2070), (6, 1646), (13, 2170), (12, 1022), (15, 2386), (13, 1646), (16, 2386),
    (6, 1346), (13, 2070), (7, 2070), (14, 2070), (15, 2146), (17, 2790), (16, 2146), (18, 2790),
    (12, 722), (15, 1986), (15, 1946), (17, 2690), (19, 194), (20, 2830), (20, 2790), (21, 2910),
    (13, 1346), (16, 1986), (16, 1946), (18, 2690), (20, 2690), (21, 2710), (21, 2690), (22, 2690)
  ],
  #[
    (1, 334), (2, 1102), (5, 542), (6, 1830), (2, 1054), (4, 1178), (6, 1758), (7, 2402),
    (5, 242), (6, 1730), (12, 1110), (13, 1730), (12, 2102), (13, 2226), (15, 2430), (16, 2430),
    (2, 954), (4, 978), (12, 2402), (13, 2426), (4, 954), (11, 954), (13, 2402), (14, 2402),
    (6, 1358), (7, 2102), (15, 2230), (16, 2230), (13, 2102), (14, 2102), (17, 2826), (18, 2826)
  ],
  #[
    (5, 194), (12, 2054), (12, 1014), (15, 2382), (6, 1634), (13, 2154), (13, 1634), (16, 2382),
    (12, 714), (15, 1982), (19, 198), (20, 2826), (15, 1934), (17, 2678), (20, 2778), (21, 2902),
    (6, 1334), (13, 2054), (15, 2134), (17, 2778), (7, 2054), (14, 2054), (16, 2134), (18, 2778),
    (13, 1334), (16, 1982), (20, 2678), (21, 2702), (16, 1934), (18, 2678), (21, 2678), (22, 2678)
  ],
  #[
    (2, 482), (3, 482), (6, 566), (7, 1210), (6, 558), (7, 1202), (8, 538), (9, 1826),
    (6, 366), (7, 1110), (13, 1110), (14, 1110), (15, 1726), (16, 1726), (17, 1830), (18, 1830),
    (6, 358), (7, 1102), (15, 1730), (16, 1730), (13, 1102), (14, 1102), (17, 1826), (18, 1826),
    (8, 238), (9, 1726), (17, 1730), (18, 1730), (17, 1726), (18, 1726), (23, 1726), (24, 1726)
  ],
  #[
    (12, 194), (19, 738), (15, 422), (20, 1766), (15, 414), (20, 1758), (17, 1138), (21, 2382),
    (15, 222), (20, 1366), (20, 346), (25, 970), (26, 194), (27, 2826), (27, 1766), (28, 2410),
    (15, 214), (20, 1358), (26, 198), (27, 2830), (20, 334), (25, 954), (27, 1758), (28, 2402),
    (17, 738), (21, 1982), (27, 1366), (28, 2110), (27, 1358), (28, 2102), (29, 2826), (30, 2826)
  ],
  #[
    (1, 294), (5, 582), (2, 1022), (6, 1790), (2, 1014), (6, 1778), (4, 1138), (7, 2382),
    (5, 222), (12, 1070), (6, 1670), (13, 1670), (12, 2022), (15, 2410), (13, 2146), (16, 2410),
    (5, 214), (12, 1054), (12, 2014), (15, 2402), (6, 1654), (13, 1654), (13, 2134), (16, 2402),
    (12, 694), (19, 238), (15, 1922), (20, 2766), (15, 1914), (20, 2758), (17, 2638), (21, 2882)
  ],
  #[
    (2, 894), (12, 2382), (4, 898), (13, 2386), (4, 894), (13, 2382), (11, 894), (14, 2382),
    (6, 1298), (15, 2170), (7, 2022), (16, 2170), (13, 2022), (17, 2766), (14, 2022), (18, 2766),
    (6, 1294), (15, 2154), (13, 2014), (17, 2758), (7, 2014), (16, 2154), (14, 2014), (18, 2758),
    (13, 1294), (20, 2638), (16, 1922), (21, 2642), (16, 1914), (21, 2638), (18, 2638), (22, 2638)
  ],
  #[
    (2, 422), (6, 586), (3, 422), (7, 1190), (6, 538), (8, 558), (7, 1142), (9, 1766),
    (6, 346), (13, 1070), (7, 1070), (14, 1070), (15, 1646), (17, 1790), (16, 1646), (18, 1790),
    (12, 214), (15, 482), (19, 698), (20, 1826), (15, 434), (17, 1178), (20, 1778), (21, 2402),
    (15, 242), (20, 366), (20, 1346), (25, 990), (26, 214), (27, 1826), (27, 2766), (28, 2430)
  ],
  #[
    (6, 298), (15, 1670), (7, 1022), (16, 1670), (13, 1022), (17, 1766), (14, 1022), (18, 1766),
    (8, 198), (17, 1670), (9, 1646), (18, 1670), (17, 1646), (23, 1646), (18, 1646), (24, 1646),
    (15, 194), (26, 238), (20, 1298), (27, 2790), (20, 294), (27, 1778), (25, 894), (28, 2382),
    (17, 698), (27, 1346), (21, 1922), (28, 2070), (27, 1298), (29, 2766), (28, 2022), (30, 2766)
  ],
  #[
    (2, 414), (6, 582), (6, 542), (8, 566), (3, 414), (7, 1178), (7, 1138), (9, 1758),
    (12, 222), (15, 486), (15, 446), (17, 1190), (19, 694), (20, 1830), (20, 1790), (21, 2410),
    (6, 334), (13, 1054), (15, 1634), (17, 1778), (7, 1054), (14, 1054), (16, 1634), (18, 1778),
    (15, 238), (20, 358), (26, 222), (27, 1830), (20, 1334), (25, 978), (27, 2758), (28, 2426)
  ],
  #[
    (6, 294), (15, 1654), (13, 1014), (17, 1758), (7, 1014), (16, 1654), (14, 1014), (18, 1758),
    (15, 198), (26, 242), (20, 298), (27, 1790), (20, 1294), (27, 2778), (25, 898), (28, 2386),
    (8, 194), (17, 1654), (17, 1634), (23, 1634), (9, 1634), (18, 1654), (18, 1634), (24, 1634),
    (17, 694), (27, 1334), (27, 1294), (29, 2758), (21, 1914), (28, 2054), (28, 2014), (30, 2758)
  ],
  #[
    (4, 538), (7, 582), (7, 542), (9, 566), (7, 538), (9, 558), (9, 538), (10, 538),
    (13, 346), (16, 486), (16, 446), (18, 1190), (20, 1190), (21, 1210), (21, 1190), (22, 1190),
    (13, 334), (16, 482), (20, 1178), (21, 1202), (16, 434), (18, 1178), (21, 1178), (22, 1178),
    (17, 238), (21, 482), (27, 366), (28, 1110), (27, 358), (28, 1102), (29, 1826), (30, 1826)
  ],
  #[
    (13, 294), (20, 1138), (16, 422), (21, 1142), (16, 414), (21, 1138), (18, 1138), (22, 1138),
    (17, 198), (27, 346), (21, 422), (28, 1070), (27, 298), (29, 1766), (28, 1022), (30, 1766),
    (17, 194), (27, 334), (27, 294), (29, 1758), (21, 414), (28, 1054), (28, 1014), (30, 1758),
    (23, 194), (29, 238), (29, 198), (31, 970), (29, 194), (31, 954), (31, 894), (32, 2382)
  ],
  #[
    (1, 194), (5, 482), (5, 422), (12, 970), (5, 414), (12, 954), (12, 894), (19, 538),
    (2, 722), (6, 1490), (6, 1470), (13, 1470), (12, 1914), (15, 2102), (15, 2022), (20, 2566),
    (2, 714), (6, 1478), (12, 1922), (15, 2110), (6, 1454), (13, 1454), (15, 2014), (20, 2558),
    (4, 738), (7, 1982), (13, 1946), (16, 2110), (13, 1934), (16, 2102), (17, 2538), (21, 2582)
  ],
  #[
    (2, 694), (12, 1982), (6, 1398), (15, 2070), (6, 1394), (15, 2054), (13, 1394), (20, 2538),
    (4, 698), (13, 1986), (7, 1922), (16, 2070), (13, 1914), (17, 2558), (16, 2022), (21, 2542),
    (4, 694), (13, 1982), (13, 1922), (17, 2566), (7, 1914), (16, 2054), (16, 2014), (21, 2538),
    (11, 694), (14, 1982), (14, 1922), (18, 2566), (14, 1914), (18, 2558), (18, 2538), (22, 2538)
  ],
  #[
    (2, 222), (6, 486), (6, 446), (13, 970), (12, 414), (15, 582), (15, 542), (20, 566),
    (3, 222), (7, 990), (7, 970), (14, 970), (19, 898), (20, 1726), (20, 1646), (25, 1190),
    (6, 238), (8, 358), (15, 1346), (17, 1490), (15, 334), (17, 978), (26, 414), (27, 1726),
    (7, 742), (9, 1366), (16, 1346), (18, 1490), (20, 1478), (21, 2102), (27, 2566), (28, 2230)
  ],
  #[
    (6, 198), (15, 1366), (8, 298), (17, 1470), (15, 294), (26, 434), (17, 898), (27, 1646),
    (7, 722), (16, 1366), (9, 1346), (18, 1470), (20, 1398), (27, 2586), (21, 2022), (28, 2170),
    (13, 722), (17, 1366), (17, 1346), (23, 1346), (20, 194), (27, 1478), (27, 1398), (29, 2566),
    (14, 722), (18, 1366), (18, 1346), (24, 1346), (25, 694), (28, 1982), (28, 1922), (30, 2566)
  ],
  #[
    (2, 214), (6, 482), (12, 422), (15, 586), (6, 434), (13, 954), (15, 538), (20, 558),
    (6, 242), (8, 366), (15, 346), (17, 990), (15, 1334), (17, 1478), (26, 422), (27, 1730),
    (3, 214), (7, 978), (19, 894), (20, 1730), (7, 954), (14, 954), (20, 1634), (25, 1178),
    (7, 738), (9, 1358), (20, 1490), (21, 2110), (16, 1334), (18, 1478), (27, 2558), (28, 2226)
  ],
  #[
    (6, 194), (15, 1358), (15, 298), (26, 446), (8, 294), (17, 1454), (17, 894), (27, 1634),
    (13, 714), (17, 1358), (20, 198), (27, 1490), (17, 1334), (23, 1334), (27, 1394), (29, 2558),
    (7, 714), (16, 1358), (20, 1394), (27, 2582), (9, 1334), (18, 1454), (21, 2014), (28, 2154),
    (14, 714), (18, 1358), (25, 698), (28, 1986), (18, 1334), (24, 1334), (28, 1914), (30, 2558)
  ],
  #[
    (4, 238), (7, 482), (13, 446), (16, 586), (13, 434), (16, 582), (17, 538), (21, 582),
    (7, 242), (9, 366), (16, 346), (18, 990), (20, 978), (21, 1102), (27, 566), (28, 1210),
    (7, 238), (9, 358), (20, 990), (21, 1110), (16, 334), (18, 978), (27, 558), (28, 1202),
    (9, 238), (10, 238), (21, 990), (22, 990), (21, 978), (22, 978), (29, 1726), (30, 1726)
  ],
  #[
    (13, 194), (20, 738), (17, 298), (27, 446), (17, 294), (27, 434), (23, 294), (29, 538),
    (16, 222), (21, 742), (21, 222), (28, 970), (27, 194), (29, 1358), (29, 298), (31, 1070),
    (16, 214), (21, 738), (27, 198), (29, 1366), (21, 214), (28, 954), (29, 294), (31, 1054),
    (18, 738), (22, 738), (28, 722), (30, 1366), (28, 714), (30, 1358), (31, 694), (32, 1982)
  ],
  #[
    (2, 194), (12, 482), (6, 422), (15, 566), (6, 414), (15, 558), (13, 894), (20, 538),
    (6, 222), (15, 366), (8, 346), (17, 970), (15, 1294), (26, 482), (17, 1398), (27, 1670),
    (6, 214), (15, 358), (15, 1298), (26, 486), (8, 334), (17, 954), (17, 1394), (27, 1654),
    (13, 694), (20, 238), (17, 1298), (27, 1470), (17, 1294), (27, 1454), (23, 1294), (29, 2538)
  ],
  #[
    (3, 194), (19, 954), (7, 898), (20, 1670), (7, 894), (20, 1654), (14, 894), (25, 1138),
    (7, 698), (20, 1470), (9, 1298), (21, 2070), (16, 1294), (27, 2538), (18, 1398), (28, 2146),
    (7, 694), (20, 1454), (16, 1298), (27, 2542), (9, 1294), (21, 2054), (18, 1394), (28, 2134),
    (14, 694), (25, 738), (18, 1298), (28, 1946), (18, 1294), (28, 1934), (24, 1294), (30, 2538)
  ],
  #[
    (4, 198), (13, 486), (7, 422), (16, 566), (13, 414), (17, 558), (16, 542), (21, 542),
    (7, 222), (16, 366), (9, 346), (18, 970), (20, 898), (27, 586), (21, 1022), (28, 1190),
    (13, 214), (17, 358), (20, 698), (27, 486), (17, 334), (23, 334), (27, 414), (29, 558),
    (16, 242), (21, 242), (21, 722), (28, 990), (27, 214), (29, 358), (29, 1298), (31, 1110)
  ],
  #[
    (7, 198), (20, 970), (9, 298), (21, 1070), (16, 294), (27, 538), (18, 898), (28, 1142),
    (9, 198), (21, 970), (10, 198), (22, 970), (21, 898), (29, 1646), (22, 898), (30, 1646),
    (16, 194), (27, 238), (21, 698), (29, 1346), (21, 194), (29, 334), (28, 894), (31, 1014),
    (18, 698), (28, 742), (22, 698), (30, 1346), (28, 694), (31, 714), (30, 1298), (32, 1922)
  ],
  #[
    (4, 194), (13, 482), (13, 422), (17, 566), (7, 414), (16, 558), (16, 538), (21, 538),
    (13, 222), (17, 366), (17, 346), (23, 346), (20, 694), (27, 482), (27, 422), (29, 566),
    (7, 214), (16, 358), (20, 894), (27, 582), (9, 334), (18, 954), (21, 1014), (28, 1178),
    (16, 238), (21, 238), (27, 222), (29, 366), (21, 714), (28, 978), (29, 1294), (31, 1102)
  ],
  #[
    (7, 194), (20, 954), (16, 298), (27, 542), (9, 294), (21, 1054), (18, 894), (28, 1138),
    (16, 198), (27, 242), (21, 198), (29, 346), (21, 694), (29, 1334), (28, 898), (31, 1022),
    (9, 194), (21, 954), (21, 894), (29, 1634), (10, 194), (22, 954), (22, 894), (30, 1634),
    (18, 694), (28, 738), (28, 698), (31, 722), (22, 694), (30, 1334), (30, 1294), (32, 1914)
  ],
  #[
    (11, 194), (14, 482), (14, 422), (18, 566), (14, 414), (18, 558), (18, 538), (22, 538),
    (14, 222), (18, 366), (18, 346), (24, 346), (25, 194), (28, 482), (28, 422), (30, 566),
    (14, 214), (18, 358), (25, 198), (28, 486), (18, 334), (24, 334), (28, 414), (30, 558),
    (18, 238), (22, 238), (28, 222), (30, 366), (28, 214), (30, 358), (31, 194), (32, 482)
  ],
  #[
    (14, 194), (25, 238), (18, 298), (28, 446), (18, 294), (28, 434), (24, 294), (30, 538),
    (18, 198), (28, 242), (22, 198), (30, 346), (28, 194), (31, 214), (30, 298), (32, 422),
    (18, 194), (28, 238), (28, 198), (31, 222), (22, 194), (30, 334), (30, 294), (32, 414),
    (24, 194), (30, 238), (30, 198), (32, 222), (30, 194), (32, 214), (32, 194), (33, 194)
  ]
]

private theorem keys5 : (reps5.map fun r => signature (graph 5 r)).Nodup := by decide

private theorem check5_0 : (List.range' 0 16).all (rowValid 5 reps5 rows5) = true := rfl

private theorem check5_16 : (List.range' 16 16).all (rowValid 5 reps5 rows5) = true := rfl

private theorem check5_32 : (List.range' 32 16).all (rowValid 5 reps5 rows5) = true := rfl

private theorem check5_48 : (List.range' 48 16).all (rowValid 5 reps5 rows5) = true := rfl

private theorem check5_64 : (List.range' 64 16).all (rowValid 5 reps5 rows5) = true := rfl

private theorem check5_80 : (List.range' 80 16).all (rowValid 5 reps5 rows5) = true := rfl

private theorem check5_96 : (List.range' 96 16).all (rowValid 5 reps5 rows5) = true := rfl

private theorem check5_112 : (List.range' 112 16).all (rowValid 5 reps5 rows5) = true := rfl

private theorem check5_128 : (List.range' 128 16).all (rowValid 5 reps5 rows5) = true := rfl

private theorem check5_144 : (List.range' 144 16).all (rowValid 5 reps5 rows5) = true := rfl

private theorem check5_160 : (List.range' 160 16).all (rowValid 5 reps5 rows5) = true := rfl

private theorem check5_176 : (List.range' 176 16).all (rowValid 5 reps5 rows5) = true := rfl

private theorem check5_192 : (List.range' 192 16).all (rowValid 5 reps5 rows5) = true := rfl

private theorem check5_208 : (List.range' 208 16).all (rowValid 5 reps5 rows5) = true := rfl

private theorem check5_224 : (List.range' 224 16).all (rowValid 5 reps5 rows5) = true := rfl

private theorem check5_240 : (List.range' 240 16).all (rowValid 5 reps5 rows5) = true := rfl

private theorem check5_256 : (List.range' 256 16).all (rowValid 5 reps5 rows5) = true := rfl

private theorem check5_272 : (List.range' 272 16).all (rowValid 5 reps5 rows5) = true := rfl

private theorem check5_288 : (List.range' 288 16).all (rowValid 5 reps5 rows5) = true := rfl

private theorem check5_304 : (List.range' 304 16).all (rowValid 5 reps5 rows5) = true := rfl

private theorem check5_320 : (List.range' 320 16).all (rowValid 5 reps5 rows5) = true := rfl

private theorem check5_336 : (List.range' 336 16).all (rowValid 5 reps5 rows5) = true := rfl

private theorem check5_352 : (List.range' 352 16).all (rowValid 5 reps5 rows5) = true := rfl

private theorem check5_368 : (List.range' 368 16).all (rowValid 5 reps5 rows5) = true := rfl

private theorem check5_384 : (List.range' 384 16).all (rowValid 5 reps5 rows5) = true := rfl

private theorem check5_400 : (List.range' 400 16).all (rowValid 5 reps5 rows5) = true := rfl

private theorem check5_416 : (List.range' 416 16).all (rowValid 5 reps5 rows5) = true := rfl

private theorem check5_432 : (List.range' 432 16).all (rowValid 5 reps5 rows5) = true := rfl

private theorem check5_448 : (List.range' 448 16).all (rowValid 5 reps5 rows5) = true := rfl

private theorem check5_464 : (List.range' 464 16).all (rowValid 5 reps5 rows5) = true := rfl

private theorem check5_480 : (List.range' 480 16).all (rowValid 5 reps5 rows5) = true := rfl

private theorem check5_496 : (List.range' 496 16).all (rowValid 5 reps5 rows5) = true := rfl

private theorem check5_512 : (List.range' 512 16).all (rowValid 5 reps5 rows5) = true := rfl

private theorem check5_528 : (List.range' 528 16).all (rowValid 5 reps5 rows5) = true := rfl

private theorem check5_544 : (List.range' 544 16).all (rowValid 5 reps5 rows5) = true := rfl

private theorem check5_560 : (List.range' 560 16).all (rowValid 5 reps5 rows5) = true := rfl

private theorem check5_576 : (List.range' 576 16).all (rowValid 5 reps5 rows5) = true := rfl

private theorem check5_592 : (List.range' 592 16).all (rowValid 5 reps5 rows5) = true := rfl

private theorem check5_608 : (List.range' 608 16).all (rowValid 5 reps5 rows5) = true := rfl

private theorem check5_624 : (List.range' 624 16).all (rowValid 5 reps5 rows5) = true := rfl

private theorem check5_640 : (List.range' 640 16).all (rowValid 5 reps5 rows5) = true := rfl

private theorem check5_656 : (List.range' 656 16).all (rowValid 5 reps5 rows5) = true := rfl

private theorem check5_672 : (List.range' 672 16).all (rowValid 5 reps5 rows5) = true := rfl

private theorem check5_688 : (List.range' 688 16).all (rowValid 5 reps5 rows5) = true := rfl

private theorem check5_704 : (List.range' 704 16).all (rowValid 5 reps5 rows5) = true := rfl

private theorem check5_720 : (List.range' 720 16).all (rowValid 5 reps5 rows5) = true := rfl

private theorem check5_736 : (List.range' 736 16).all (rowValid 5 reps5 rows5) = true := rfl

private theorem check5_752 : (List.range' 752 16).all (rowValid 5 reps5 rows5) = true := rfl

private theorem check5_768 : (List.range' 768 16).all (rowValid 5 reps5 rows5) = true := rfl

private theorem check5_784 : (List.range' 784 16).all (rowValid 5 reps5 rows5) = true := rfl

private theorem check5_800 : (List.range' 800 16).all (rowValid 5 reps5 rows5) = true := rfl

private theorem check5_816 : (List.range' 816 16).all (rowValid 5 reps5 rows5) = true := rfl

private theorem check5_832 : (List.range' 832 16).all (rowValid 5 reps5 rows5) = true := rfl

private theorem check5_848 : (List.range' 848 16).all (rowValid 5 reps5 rows5) = true := rfl

private theorem check5_864 : (List.range' 864 16).all (rowValid 5 reps5 rows5) = true := rfl

private theorem check5_880 : (List.range' 880 16).all (rowValid 5 reps5 rows5) = true := rfl

private theorem check5_896 : (List.range' 896 16).all (rowValid 5 reps5 rows5) = true := rfl

private theorem check5_912 : (List.range' 912 16).all (rowValid 5 reps5 rows5) = true := rfl

private theorem check5_928 : (List.range' 928 16).all (rowValid 5 reps5 rows5) = true := rfl

private theorem check5_944 : (List.range' 944 16).all (rowValid 5 reps5 rows5) = true := rfl

private theorem check5_960 : (List.range' 960 16).all (rowValid 5 reps5 rows5) = true := rfl

private theorem check5_976 : (List.range' 976 16).all (rowValid 5 reps5 rows5) = true := rfl

private theorem check5_992 : (List.range' 992 16).all (rowValid 5 reps5 rows5) = true := rfl

private theorem check5_1008 : (List.range' 1008 16).all (rowValid 5 reps5 rows5) = true := rfl

private theorem check5 (i : ℕ) (hi : i < 2 ^ edgeCount 5) :
    rowValid 5 reps5 rows5 i = true := by
  change i < 1024 at hi
  by_cases h : i < 16
  · exact List.all_eq_true.mp check5_0 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 32
  · exact List.all_eq_true.mp check5_16 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 48
  · exact List.all_eq_true.mp check5_32 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 64
  · exact List.all_eq_true.mp check5_48 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 80
  · exact List.all_eq_true.mp check5_64 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 96
  · exact List.all_eq_true.mp check5_80 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 112
  · exact List.all_eq_true.mp check5_96 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 128
  · exact List.all_eq_true.mp check5_112 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 144
  · exact List.all_eq_true.mp check5_128 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 160
  · exact List.all_eq_true.mp check5_144 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 176
  · exact List.all_eq_true.mp check5_160 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 192
  · exact List.all_eq_true.mp check5_176 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 208
  · exact List.all_eq_true.mp check5_192 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 224
  · exact List.all_eq_true.mp check5_208 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 240
  · exact List.all_eq_true.mp check5_224 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 256
  · exact List.all_eq_true.mp check5_240 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 272
  · exact List.all_eq_true.mp check5_256 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 288
  · exact List.all_eq_true.mp check5_272 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 304
  · exact List.all_eq_true.mp check5_288 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 320
  · exact List.all_eq_true.mp check5_304 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 336
  · exact List.all_eq_true.mp check5_320 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 352
  · exact List.all_eq_true.mp check5_336 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 368
  · exact List.all_eq_true.mp check5_352 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 384
  · exact List.all_eq_true.mp check5_368 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 400
  · exact List.all_eq_true.mp check5_384 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 416
  · exact List.all_eq_true.mp check5_400 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 432
  · exact List.all_eq_true.mp check5_416 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 448
  · exact List.all_eq_true.mp check5_432 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 464
  · exact List.all_eq_true.mp check5_448 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 480
  · exact List.all_eq_true.mp check5_464 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 496
  · exact List.all_eq_true.mp check5_480 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 512
  · exact List.all_eq_true.mp check5_496 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 528
  · exact List.all_eq_true.mp check5_512 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 544
  · exact List.all_eq_true.mp check5_528 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 560
  · exact List.all_eq_true.mp check5_544 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 576
  · exact List.all_eq_true.mp check5_560 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 592
  · exact List.all_eq_true.mp check5_576 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 608
  · exact List.all_eq_true.mp check5_592 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 624
  · exact List.all_eq_true.mp check5_608 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 640
  · exact List.all_eq_true.mp check5_624 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 656
  · exact List.all_eq_true.mp check5_640 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 672
  · exact List.all_eq_true.mp check5_656 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 688
  · exact List.all_eq_true.mp check5_672 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 704
  · exact List.all_eq_true.mp check5_688 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 720
  · exact List.all_eq_true.mp check5_704 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 736
  · exact List.all_eq_true.mp check5_720 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 752
  · exact List.all_eq_true.mp check5_736 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 768
  · exact List.all_eq_true.mp check5_752 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 784
  · exact List.all_eq_true.mp check5_768 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 800
  · exact List.all_eq_true.mp check5_784 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 816
  · exact List.all_eq_true.mp check5_800 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 832
  · exact List.all_eq_true.mp check5_816 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 848
  · exact List.all_eq_true.mp check5_832 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 864
  · exact List.all_eq_true.mp check5_848 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 880
  · exact List.all_eq_true.mp check5_864 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 896
  · exact List.all_eq_true.mp check5_880 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 912
  · exact List.all_eq_true.mp check5_896 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 928
  · exact List.all_eq_true.mp check5_912 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 944
  · exact List.all_eq_true.mp check5_928 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 960
  · exact List.all_eq_true.mp check5_944 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 976
  · exact List.all_eq_true.mp check5_960 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 992
  · exact List.all_eq_true.mp check5_976 i (List.mem_range'_1.mpr (by omega))
  by_cases h : i < 1008
  · exact List.all_eq_true.mp check5_992 i (List.mem_range'_1.mpr (by omega))
  exact List.all_eq_true.mp check5_1008 i (List.mem_range'_1.mpr (by omega))

private theorem recover {n : ℕ} {reps : List ℕ} {rows : Array (Array (ℕ × ℕ))}
    (hn : n ≤ 5)
    (hkeys : (reps.map fun r => signature (graph n r)).Nodup)
    (hrows : ∀ i < 2 ^ edgeCount n, rowValid n reps rows i = true)
    (G H : Fin n → Fin n → Bool)
    (hdiag : ∀ x, G x x = false ∧ H x x = false)
    (hsym : ∀ x y, G x y = G y x ∧ H x y = H y x)
    (hdeck : ∃ π : Equiv.Perm (Fin n), ∀ u, CardIso G H u (π u)) :
    ∃ φ : Equiv.Perm (Fin n), ∀ x y, G x y = H (φ x) (φ y) := by
  obtain ⟨π, hπ⟩ := hdeck
  have hsig := signature_eq π hπ
  let a := bitsToNat (edgeCount n) (readEdge G)
  let b := bitsToNat (edgeCount n) (readEdge H)
  have ha : graph n a = G := graph_encode hn G (fun i => (hdiag i).1) (fun i j => (hsym i j).1)
  have hb : graph n b = H := graph_encode hn H (fun i => (hdiag i).2) (fun i j => (hsym i j).2)
  rw [← ha, ← hb] at hsig ⊢
  exact classify hkeys (hrows a (bitsToNat_lt _ _)) (hrows b (bitsToNat_lt _ _)) hsig

theorem small_n345_kelly_ok : SmallGraphsThreeToFiveKellyShardSpec := by
  intro n G H hlo hhi hdiag hsym hdeck
  have hn : n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases hn with rfl | rfl | rfl
  · exact recover hhi keys3 check3 G H hdiag hsym hdeck
  · exact recover hhi keys4 check4 G H hdiag hsym hdeck
  · exact recover hhi keys5 check5 G H hdiag hsym hdeck

#print axioms small_n345_kelly_ok

end UlamKellyReconstrDag.SmallGraphsThreeToFiveKellyShard
