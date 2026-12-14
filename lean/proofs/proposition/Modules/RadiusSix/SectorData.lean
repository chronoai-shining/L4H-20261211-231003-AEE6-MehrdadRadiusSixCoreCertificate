import RadiusSix.ForcedCache

namespace RadiusSix

open scoped BigOperators

def gridCondition (q : Point) : Prop := -96 ≤ q.1 ∧ q.1 ≤ 96 ∧ availableAt q

def sector (q : Point) : Prop := q.2 < q.1 ∧ q.1 < 0

instance (q : Point) : Decidable (sector q) := by unfold sector; infer_instance

def near (p : Point) : Finset Point :=
  (availableNeighbors p).filter (fun q => ¬ cachedForced q)

def deficit (p : Point) : ℕ :=
  85 - ((availableNeighbors p).filter cachedForced).card

theorem near_lower {chosen : Finset Point} (hcore : IsCore 85 ball chosen)
    (hsub : ∀ q ∈ chosen, gridCondition q) {p : Point} (hp : p ∈ chosen) :
    deficit p ≤ (chosen ∩ near p).card := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := chosen ∩ ball p) cachedForced
  have hle : (chosen ∩ ball p).filter cachedForced ⊆ (availableNeighbors p).filter cachedForced := by
    intro q hq
    obtain ⟨h,hf⟩ := Finset.mem_filter.mp hq
    obtain ⟨hs,hb⟩ := Finset.mem_inter.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hb,hsub q hs⟩,hf⟩
  have hEq : (chosen ∩ ball p).filter (fun q => ¬cachedForced q) = chosen ∩ near p := by
    ext q
    constructor
    · intro hq
      obtain ⟨h,hf⟩ := Finset.mem_filter.mp hq
      obtain ⟨hs,hb⟩ := Finset.mem_inter.mp h
      exact Finset.mem_inter.mpr ⟨hs,Finset.mem_filter.mpr ⟨
        Finset.mem_filter.mpr ⟨hb,hsub q hs⟩,hf⟩⟩
    · intro hq
      obtain ⟨hs,h⟩ := Finset.mem_inter.mp hq
      obtain ⟨ha,hf⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hs,(Finset.mem_filter.mp ha).1⟩,hf⟩
  rw [hEq] at hsplit
  have hc := hcore.2 p hp
  have hn := Finset.card_le_card hle
  unfold deficit
  omega

def firstCenter : Point := (-49,-66)
def secondCenter : Point := (-37,-75)
def thirdCenter : Point := (-27,-81)
def fourthCenter : Point := (-43,-70)

private def omitList : List Point :=
  [(-49,-65),(-49,-64),(-48,-66),(-48,-65),(-48,-64),(-47,-67),(-47,-66),
   (-47,-65),(-47,-64),(-46,-67),(-46,-66),(-46,-65),(-46,-64),(-45,-68),
   (-45,-67),(-45,-66),(-45,-65),(-45,-64),(-44,-69),(-44,-68),(-44,-67),
   (-44,-66),(-44,-65),(-44,-64),(-43,-69),(-43,-68),(-43,-67),(-43,-66),
   (-43,-65),(-43,-64)]

def omitPoints : Finset Point := omitList.toFinset

def cover : Finset Point :=
  near firstCenter ∪ near secondCenter ∪ near thirdCenter ∪ near fourthCenter

def eligible : Finset Point := cover \ omitPoints

def coveredOptional (q : Point) : Prop := sector q ∧ ¬ cachedForced q

instance (q : Point) : Decidable (coveredOptional q) := by
  unfold coveredOptional
  infer_instance

def nearCheck (p q : Point) : Prop :=
  (p.1 - 6 ≤ q.1 ∧ q.1 ≤ p.1 + 6 ∧ p.2 - 6 ≤ q.2 ∧ q.2 ≤ p.2 + 6) ∧
    gridCondition q ∧ ¬ cachedForced q

instance (p q : Point) : Decidable (nearCheck p q) := by
  unfold nearCheck gridCondition
  infer_instance

theorem mem_near_iff (p q : Point) : q ∈ near p ↔ nearCheck p q := by
  rw [near, availableNeighbors, Finset.mem_filter, Finset.mem_filter, mem_ball]
  unfold nearCheck gridCondition
  exact and_assoc

def coefficient (q : Point) : ℤ :=
  (if nearCheck firstCenter q then 17 else 0) +
  (if nearCheck secondCenter q then 16 else 0) +
  (if nearCheck thirdCenter q then 1 else 0) +
  (if nearCheck fourthCenter q then 1 else 0) -
  (if q = fourthCenter then 17 else 0)

theorem forced_centers :
    cachedForced firstCenter ∧ cachedForced secondCenter ∧ cachedForced thirdCenter := by
  decide +kernel

theorem center_deficits :
    deficit firstCenter = 16 ∧ deficit secondCenter = 7 ∧
      deficit thirdCenter = 3 ∧ deficit fourthCenter = 17 := by
  decide +kernel

theorem fourth_mem_cover : fourthCenter ∈ near fourthCenter := by decide +kernel
theorem fourth_not_omitted : fourthCenter ∉ omitPoints := by decide +kernel

private def ballInSector (p : Point) : Prop :=
  p.1 + 6 < 0 ∧ p.2 + 6 < p.1 - 6

private instance (p : Point) : Decidable (ballInSector p) := by
  unfold ballInSector
  infer_instance

private theorem near_in_sector {p q : Point}
    (hp : ballInSector p) (hq : q ∈ near p) : coveredOptional q := by
  obtain ⟨⟨hxL, hxU, hyL, hyU⟩, _, hopt⟩ := (mem_near_iff p q).1 hq
  obtain ⟨hneg, hsep⟩ := hp
  exact ⟨⟨by omega, by omega⟩, hopt⟩

theorem cover_in_sector : ∀ q ∈ cover, coveredOptional q := by
  intro q hq
  simp only [cover, Finset.mem_union] at hq
  rcases hq with ((h | h) | h) | h
  · exact near_in_sector (by decide) h
  · exact near_in_sector (by decide) h
  · exact near_in_sector (by decide) h
  · exact near_in_sector (by decide) h

private theorem omit_sector : ∀ q ∈ omitPoints, ballInSector q := by decide +kernel

private def deficitOK (p : Point) : Bool := decide (20 < deficit p)

private def omitBlock (i : ℕ) : List Point := (omitList.drop (5 * i)).take 5

private theorem deficitBlock0 : (omitBlock 0).all deficitOK = true := by decide +kernel
private theorem deficitBlock1 : (omitBlock 1).all deficitOK = true := by decide +kernel
private theorem deficitBlock2 : (omitBlock 2).all deficitOK = true := by decide +kernel
private theorem deficitBlock3 : (omitBlock 3).all deficitOK = true := by decide +kernel
private theorem deficitBlock4 : (omitBlock 4).all deficitOK = true := by decide +kernel
private theorem deficitBlock5 : (omitBlock 5).all deficitOK = true := by decide +kernel

private theorem omit_deficits : ∀ q ∈ omitPoints, 20 < deficit q := by
  have blocks : omitList =
      omitBlock 0 ++ omitBlock 1 ++ omitBlock 2 ++ omitBlock 3 ++ omitBlock 4 ++ omitBlock 5 := by rfl
  have checked : omitList.all deficitOK = true := by
    rw [blocks]
    simp only [List.all_append, deficitBlock0, deficitBlock1, deficitBlock2, deficitBlock3,
      deficitBlock4, deficitBlock5, Bool.and_self]
  intro q hq
  exact of_decide_eq_true (List.all_eq_true.mp checked q (List.mem_toFinset.mp hq))

theorem omit_valid : ∀ q ∈ omitPoints,
    20 < deficit q ∧ ∀ r ∈ near q, coveredOptional r :=
  fun q hq => ⟨omit_deficits q hq, fun _ hr => near_in_sector (omit_sector q hq) hr⟩

end RadiusSix
