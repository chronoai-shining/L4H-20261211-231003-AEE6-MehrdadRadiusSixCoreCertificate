import RadiusSix.Boundary

namespace RadiusSix

open scoped BigOperators

private def coverRow (boundary : Finset Point) (y : ℤ) : Finset ℤ :=
  (boundary.filter fun p => p.2 - 6 ≤ y ∧ y ≤ p.2 + 6).biUnion (fun p => slice p y)

private theorem mem_coverRow (boundary : Finset Point) (x y : ℤ) :
    x ∈ coverRow boundary y ↔ ∃ p ∈ boundary, (x,y) ∈ availableNeighbors p := by
  constructor
  · intro hrow
    obtain ⟨p,hp,hx⟩ := Finset.mem_biUnion.mp hrow
    obtain ⟨hwalk,hpy⟩ := Finset.mem_filter.mp hp
    obtain ⟨hxrange,hbounds⟩ := (mem_slice p x y).mp hx
    have hm : (x,y) ∈ ball p := (mem_ball p (x,y)).2 ⟨
      (Finset.mem_Icc.mp hxrange).1, (Finset.mem_Icc.mp hxrange).2,hpy⟩
    exact ⟨p,hwalk,Finset.mem_filter.mpr ⟨hm,hbounds⟩⟩
  · rintro ⟨p,hp,hn⟩
    obtain ⟨hb,ha⟩ := Finset.mem_filter.mp hn
    obtain ⟨hxl,hxu,hyl,hyu⟩ := (mem_ball p (x,y)).mp hb
    exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,hyl,hyu⟩,
      (mem_slice p x y).mpr ⟨Finset.mem_Icc.mpr ⟨hxl,hxu⟩,ha⟩⟩

@[irreducible] def forcedRow (y : ℤ) : Finset ℤ := coverRow boundaryWalk.toFinset y

theorem forcedRow_mem (x y : ℤ) :
    x ∈ forcedRow y ↔ ∃ p ∈ boundaryWalk, (x,y) ∈ availableNeighbors p := by
  unfold forcedRow
  simp only [mem_coverRow, List.mem_toFinset]

def atHeight (y : ℤ) : ℤ ↪ Point :=
  ⟨fun x => (x,y), fun _ _ h => congrArg Prod.fst h⟩

def forcedRowPoints (y : ℤ) : Finset Point := (forcedRow y).map (atHeight y)

private def assembleRows (ys : Finset ℤ) (row : ℤ → Finset ℤ) : Finset Point :=
  ys.biUnion (fun y => (row y).map (atHeight y))

private theorem row_mem (ys : Finset ℤ) (row : ℤ → Finset ℤ) (q : Point) :
    q ∈ assembleRows ys row ↔ q.2 ∈ ys ∧ q.1 ∈ row q.2 := by
  constructor
  · intro h
    obtain ⟨y,hy,hm⟩ := Finset.mem_biUnion.mp h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hm
    exact ⟨hy,hx⟩
  · intro h
    exact Finset.mem_biUnion.mpr ⟨q.2,h.1,Finset.mem_map.mpr ⟨q.1,h.2,rfl⟩⟩

@[irreducible] def forcedPoints : Finset Point :=
  assembleRows (Finset.Icc (-96 : ℤ) 96) forcedRow

theorem mem_forcedPoints (q : Point) :
    q ∈ forcedPoints ↔ q.2 ∈ Finset.Icc (-96 : ℤ) 96 ∧ q.1 ∈ forcedRow q.2 := by
  unfold forcedPoints
  exact row_mem _ _ q

theorem row_points_mem {chosen : Finset Point} (hcore : IsCore 85 ball chosen)
    (hsub : ∀ q ∈ chosen, -96 ≤ q.1 ∧ q.1 ≤ 96 ∧ availableAt q)
    (hseed : seed ∈ chosen) (x y : ℤ) (hx : x ∈ forcedRow y) :
    (x,y) ∈ chosen :=
  match (forcedRow_mem x y).mp hx with
  | ⟨p,hp,hn⟩ => @forced_boundary_neighbors chosen hcore hsub hseed p hp (x,y) hn

theorem forcedPoints_subset {chosen : Finset Point} (hcore : IsCore 85 ball chosen)
    (hsub : ∀ q ∈ chosen, -96 ≤ q.1 ∧ q.1 ≤ 96 ∧ availableAt q)
    (hseed : seed ∈ chosen) : forcedPoints ⊆ chosen :=
  fun {q} hq => row_points_mem hcore hsub hseed q.1 q.2 ((mem_forcedPoints q).mp hq).2

private theorem card_rows (ys : Finset ℤ) (row : ℤ → Finset ℤ) :
    (assembleRows ys row).card = ∑ y ∈ ys, (row y).card := by
  unfold assembleRows
  rw [Finset.card_biUnion]
  · simp only [Finset.card_map]
  · intro x _ y _ hxy
    apply Finset.disjoint_left.mpr
    intro p hx hy
    obtain ⟨u,_,hu⟩ := Finset.mem_map.mp hx
    obtain ⟨v,_,hv⟩ := Finset.mem_map.mp hy
    have h1 : x = p.2 := congrArg Prod.snd hu
    have h2 : y = p.2 := congrArg Prod.snd hv
    exact hxy (h1.trans h2.symm)

theorem forcedPoints_card_eq :
    forcedPoints.card = ∑ y ∈ Finset.Icc (-96 : ℤ) 96, (forcedRow y).card := by
  unfold forcedPoints
  exact card_rows _ _

end RadiusSix
