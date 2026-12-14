import RadiusSix.Ball

namespace RadiusSix

def availableAt (p : Point) : Prop :=
  let c := rowCuts[(p.2 + 96).toNat]!
  (-96 ≤ p.2 ∧ p.2 ≤ 96 ∧ c.left ≤ p.1 ∧ p.1 ≤ c.right)

instance (p : Point) : Decidable (availableAt p) := by
  unfold availableAt
  infer_instance

theorem centered_available_box {p : Point} (hp : inHull p) :
    -96 ≤ (centered p).1 ∧ (centered p).1 ≤ 96 ∧ availableAt (centered p) := by
  obtain ⟨⟨hxl,hxu⟩,⟨hyl,hyu⟩⟩ := centered_box hp
  let y : Fin 193 := ⟨((centered p).2 + 96).toNat, by omega⟩
  have hy : (centered p).2 = rowY y := by unfold rowY y; dsimp; omega
  have hrow := supports_row hp y hy
  exact ⟨hxl,hxu,hyl,hyu,hrow.1,hrow.2⟩

def availableNeighbors (p : Point) : Finset Point :=
  (ball p).filter (fun q => -96 ≤ q.1 ∧ q.1 ≤ 96 ∧ availableAt q)

theorem forcedNeighbors {chosen : Finset Point}
    (hcore : IsCore 85 ball chosen)
    (hsub : ∀ q ∈ chosen, -96 ≤ q.1 ∧ q.1 ≤ 96 ∧ availableAt q)
    {p : Point} (hp : p ∈ chosen) (hdegree : (availableNeighbors p).card = 85) :
    availableNeighbors p ⊆ chosen := by
  have hle : chosen ∩ ball p ⊆ availableNeighbors p := by
    intro q hq
    obtain ⟨hs,hb⟩ := Finset.mem_inter.mp hq
    exact Finset.mem_filter.mpr ⟨hb,hsub q hs⟩
  have heq := Finset.eq_of_subset_of_card_le hle (hdegree ▸ hcore.2 p hp)
  rw [← heq]
  exact Finset.inter_subset_left

def boundaryWalk : List Point := [
  (-96, -3), (-95, -9), (-94, -14), (-93, -18), (-92, -21), (-91, -24),
  (-89, -29), (-88, -31), (-87, -33), (-86, -35), (-83, -40), (-81, -43),
  (-79, -46), (-76, -50), (-72, -55), (-67, -61), (-66, -62), (-65, -63),
  (-64, -64), (-63, -65), (-62, -66), (-61, -67), (-55, -72), (-50, -76),
  (-46, -79), (-43, -81), (-40, -83), (-35, -86), (-33, -87), (-31, -88),
  (-29, -89), (-24, -91), (-21, -92), (-18, -93), (-14, -94), (-9, -95),
  (-3, -96), (-2, -96), (-1, -96), (0, -96), (1, -96), (2, -96),
  (3, -96), (9, -95), (14, -94), (18, -93), (21, -92), (24, -91),
  (29, -89), (31, -88), (33, -87), (35, -86), (40, -83), (43, -81),
  (46, -79), (50, -76), (55, -72), (61, -67), (62, -66), (63, -65),
  (64, -64), (65, -63), (66, -62), (67, -61), (72, -55), (76, -50),
  (79, -46), (81, -43), (83, -40), (86, -35), (87, -33), (88, -31),
  (89, -29), (91, -24), (92, -21), (93, -18), (94, -14), (95, -9),
  (96, -3), (96, -2), (96, -1), (96, 0), (96, 1), (96, 2),
  (96, 3), (95, 9), (94, 14), (93, 18), (92, 21), (91, 24),
  (89, 29), (88, 31), (87, 33), (86, 35), (83, 40), (81, 43),
  (79, 46), (76, 50), (72, 55), (67, 61), (66, 62), (65, 63),
  (64, 64), (63, 65), (62, 66), (61, 67), (55, 72), (50, 76),
  (46, 79), (43, 81), (40, 83), (35, 86), (33, 87), (31, 88),
  (29, 89), (24, 91), (21, 92), (18, 93), (14, 94), (9, 95),
  (3, 96), (2, 96), (1, 96), (0, 96), (-1, 96), (-2, 96),
  (-3, 96), (-9, 95), (-14, 94), (-18, 93), (-21, 92), (-24, 91),
  (-29, 89), (-31, 88), (-33, 87), (-35, 86), (-40, 83), (-43, 81),
  (-46, 79), (-50, 76), (-55, 72), (-61, 67), (-62, 66), (-63, 65),
  (-64, 64), (-65, 63), (-66, 62), (-67, 61), (-72, 55), (-76, 50),
  (-79, 46), (-81, 43), (-83, 40), (-86, 35), (-87, 33), (-88, 31),
  (-89, 29), (-91, 24), (-92, 21), (-93, 18), (-94, 14), (-95, 9),
  (-96, 3), (-96, 2), (-96, 1), (-96, 0), (-96, -1), (-96, -2)
]

theorem boundary_start : boundaryWalk.head? = some seed := by decide

def slice (p : Point) (y : ℤ) : Finset ℤ :=
  if -96 ≤ y ∧ y ≤ 96 then
    let c := rowCuts[(y + 96).toNat]!
    Finset.Icc (max (p.1 - 6) (max (-96) c.left)) (min (p.1 + 6) (min 96 c.right))
  else ∅

def sliceCard (p : Point) (y : ℤ) : ℕ :=
  if -96 ≤ y ∧ y ≤ 96 then
    let c := rowCuts[(y + 96).toNat]!
    let lo := max (p.1 - 6) (max (-96) c.left)
    let hi := min (p.1 + 6) (min 96 c.right)
    (hi + 1 - lo).toNat
  else 0

theorem sliceCard_eq (p : Point) (y : ℤ) : sliceCard p y = (slice p y).card := by
  unfold sliceCard slice
  split <;> simp [*, Int.card_Icc]

def degreeFast (p : Point) : ℕ :=
  ∑ y ∈ Finset.Icc (p.2 - 6) (p.2 + 6), sliceCard p y

theorem mem_slice (p : Point) (x y : ℤ) :
    x ∈ slice p y ↔
      x ∈ Finset.Icc (p.1 - 6) (p.1 + 6) ∧
        -96 ≤ x ∧ x ≤ 96 ∧ availableAt (x,y) := by
  by_cases hy : -96 ≤ y ∧ y ≤ 96
  · rw [slice, ite_eq_left hy]
    simp only [availableAt, Finset.mem_Icc, max_le_iff, le_min_iff, hy.1, hy.2,
      true_and]
    generalize rowCuts[(y + 96).toNat]! = c
    exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2.1,h.2.2.1,h.1.2.2,h.2.2.2⟩,
      fun h => ⟨⟨h.1.1,h.2.1,h.2.2.2.1⟩,h.1.2,h.2.2.1,h.2.2.2.2⟩⟩
  · rw [slice, ite_eq_right hy]
    simp only [availableAt, Finset.notMem_empty, Finset.mem_Icc]
    constructor
    · exact False.elim
    · intro h
      exact hy ⟨h.2.2.2.1,h.2.2.2.2.1⟩

theorem degreeFast_eq (p : Point) : degreeFast p = (availableNeighbors p).card := by
  rw [availableNeighbors, ball_as_product, Finset.card_filter, Finset.sum_product,
    Finset.sum_comm]
  unfold degreeFast
  apply Finset.sum_congr rfl
  intro y hy
  rw [sliceCard_eq, ← Finset.card_filter]
  congr 1
  ext x
  rw [mem_slice, Finset.mem_filter]

private theorem boundary_chain' : boundaryWalk.IsChain (fun p q =>
    -96 ≤ q.1 ∧ q.1 ≤ 96 ∧ availableAt q ∧
    p.1 - 6 ≤ q.1 ∧ q.1 ≤ p.1 + 6 ∧ p.2 - 6 ≤ q.2 ∧ q.2 ≤ p.2 + 6) := by
  decide +kernel

theorem boundary_chain : boundaryWalk.IsChain (fun p q => q ∈ availableNeighbors p) := by
  apply List.IsChain.imp _ boundary_chain'
  intro p q h
  exact Finset.mem_filter.mpr ⟨(mem_ball p q).mpr h.2.2.2, h.1,h.2.1,h.2.2.1⟩

private def degreeOK (p : Point) : Bool := decide (degreeFast p = 85)

private def boundaryBlock (i : ℕ) : List Point := (boundaryWalk.drop (21 * i)).take 21

private theorem degreeBlock0 : (boundaryBlock 0).all degreeOK = true := by decide +kernel
private theorem degreeBlock1 : (boundaryBlock 1).all degreeOK = true := by decide +kernel
private theorem degreeBlock2 : (boundaryBlock 2).all degreeOK = true := by decide +kernel
private theorem degreeBlock3 : (boundaryBlock 3).all degreeOK = true := by decide +kernel
private theorem degreeBlock4 : (boundaryBlock 4).all degreeOK = true := by decide +kernel
private theorem degreeBlock5 : (boundaryBlock 5).all degreeOK = true := by decide +kernel
private theorem degreeBlock6 : (boundaryBlock 6).all degreeOK = true := by decide +kernel
private theorem degreeBlock7 : (boundaryBlock 7).all degreeOK = true := by decide +kernel

private theorem boundary_degrees_fast : ∀ p ∈ boundaryWalk, degreeFast p = 85 := by
  have blocks : boundaryWalk =
      boundaryBlock 0 ++ boundaryBlock 1 ++ boundaryBlock 2 ++ boundaryBlock 3 ++
      boundaryBlock 4 ++ boundaryBlock 5 ++ boundaryBlock 6 ++ boundaryBlock 7 := by rfl
  have checked : boundaryWalk.all degreeOK = true := by
    rw [blocks]
    simp only [List.all_append, degreeBlock0, degreeBlock1, degreeBlock2, degreeBlock3,
      degreeBlock4, degreeBlock5, degreeBlock6, degreeBlock7, Bool.and_self]
  intro p hp
  exact of_decide_eq_true (List.all_eq_true.mp checked p hp)

theorem boundary_degrees : ∀ p ∈ boundaryWalk, (availableNeighbors p).card = 85 := by
  intro p hp
  rw [← degreeFast_eq]
  exact boundary_degrees_fast p hp

private theorem force_chain {chosen : Finset Point} (hcore : IsCore 85 ball chosen)
    (hsub : ∀ q ∈ chosen, -96 ≤ q.1 ∧ q.1 ≤ 96 ∧ availableAt q) (points : List Point)
    (hwalk : points.IsChain (fun p q => q ∈ availableNeighbors p))
    (hdegree : ∀ p ∈ points, (availableNeighbors p).card = 85)
    (hstart : ∀ p, points.head? = some p → p ∈ chosen) :
    ∀ p ∈ points, availableNeighbors p ⊆ chosen := by
  induction points with
  | nil => simp
  | cons p ps ih =>
    have hp : p ∈ chosen := hstart p rfl
    have hforce : availableNeighbors p ⊆ chosen :=
      forcedNeighbors hcore hsub hp (hdegree p (by simp))
    have hwalk' : ps.IsChain (fun p q => q ∈ availableNeighbors p) := by
      cases ps with
      | nil => simp
      | cons q qs => exact (List.isChain_cons_cons.mp hwalk).2
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hmem
    · exact hforce
    · apply ih hwalk' (fun r hr => hdegree r (List.mem_cons_of_mem _ hr)) _ q hmem
      intro z hz
      cases ps with
      | nil => simp at hz
      | cons u us =>
        simp only [List.head?_cons, Option.some.injEq] at hz
        subst z
        exact hforce (List.isChain_cons_cons.mp hwalk).1

theorem forced_boundary_neighbors {chosen : Finset Point} (hcore : IsCore 85 ball chosen)
    (hsub : ∀ q ∈ chosen, -96 ≤ q.1 ∧ q.1 ≤ 96 ∧ availableAt q) (hseed : seed ∈ chosen) :
    ∀ p ∈ boundaryWalk, availableNeighbors p ⊆ chosen := by
  apply force_chain hcore hsub _ boundary_chain boundary_degrees
  intro p hp
  rw [boundary_start] at hp
  have he : seed = p := Option.some.inj hp
  exact he ▸ hseed

end RadiusSix
