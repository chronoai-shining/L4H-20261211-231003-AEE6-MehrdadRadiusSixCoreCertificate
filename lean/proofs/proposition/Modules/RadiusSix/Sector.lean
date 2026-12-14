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

def omitPoints : Finset Point :=
  {(-49,-65),(-49,-64),(-48,-66),(-48,-65),(-48,-64),(-47,-67),(-47,-66),
   (-47,-65),(-47,-64),(-46,-67),(-46,-66),(-46,-65),(-46,-64),(-45,-68),
   (-45,-67),(-45,-66),(-45,-65),(-45,-64),(-44,-69),(-44,-68),(-44,-67),
   (-44,-66),(-44,-65),(-44,-64),(-43,-69),(-43,-68),(-43,-67),(-43,-66),
   (-43,-65),(-43,-64)}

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

theorem cover_in_sector : ∀ q ∈ cover, coveredOptional q := by
  decide +kernel

theorem omit_valid : ∀ q ∈ omitPoints,
    20 < deficit q ∧ ∀ r ∈ near q, coveredOptional r := by
  decide +kernel

theorem excess_sum : (∑ q ∈ eligible, max 0 (coefficient q - 17)) = 42 := by
  decide +kernel

def sectorSelected (chosen : Finset Point) : Finset Point := chosen.filter coveredOptional

theorem missing_omitted {chosen : Finset Point} (hcore : IsCore 85 ball chosen)
    (hsub : ∀ q ∈ chosen, gridCondition q)
    (hsmall : (sectorSelected chosen).card ≤ 20) :
    Disjoint chosen omitPoints := by
  apply Finset.disjoint_left.mpr
  intro q hs ho
  have hv := omit_valid q ho
  have hmin := near_lower hcore hsub hs
  have hle : chosen ∩ near q ⊆ sectorSelected chosen := by
    intro pt hpt
    obtain ⟨hsel,hnear⟩ := Finset.mem_inter.mp hpt
    exact Finset.mem_filter.mpr ⟨hsel,hv.2 pt hnear⟩
  have hcard := Finset.card_le_card hle
  omega

private theorem card_indicator (S : Finset Point) (pred : Point → Prop) [DecidablePred pred] :
    (∑ q ∈ S, if pred q then (1 : ℤ) else 0) = ((S.filter pred).card : ℤ) := by
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro q _
  split_ifs <;> rfl

private theorem count_near_on_eligible (chosen : Finset Point)
    (havoid : Disjoint chosen omitPoints) (p : Point) (hp : near p ⊆ cover) :
    ((chosen ∩ eligible).filter fun q => q ∈ near p).card = (chosen ∩ near p).card := by
  congr 1
  ext q
  simp only [Finset.mem_filter, Finset.mem_inter, eligible, Finset.mem_sdiff]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  · intro h
    exact ⟨⟨h.1,hp h.2,fun hn => Finset.disjoint_left.mp havoid h.1 hn⟩,h.2⟩

private theorem singleton_indicator (S : Finset Point) (p : Point) :
    (∑ q ∈ S, if q = p then (1 : ℤ) else 0) = if p ∈ S then 1 else 0 := by
  rw [Finset.sum_ite_eq']

theorem sector_at_least_twenty_one {chosen : Finset Point}
    (hcore : IsCore 85 ball chosen) (hsub : ∀ q ∈ chosen, gridCondition q)
    (hforced : forcedPoints ⊆ chosen) : 21 ≤ (sectorSelected chosen).card := by
  by_contra! h
  have hsmall : (sectorSelected chosen).card ≤ 20 := by omega
  have havoid := missing_omitted hcore hsub hsmall
  let selected := chosen ∩ eligible
  have hnear1 : near firstCenter ⊆ cover :=
    fun _ hq => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hq))
  have hnear2 : near secondCenter ⊆ cover :=
    fun _ hq => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hq))
  have hnear3 : near thirdCenter ⊆ cover :=
    fun _ hq => Finset.mem_union_left _ (Finset.mem_union_right _ hq)
  have hnear4 : near fourthCenter ⊆ cover := fun _ hq => Finset.mem_union_right _ hq
  have hp1 := hforced ((cachedForced_iff firstCenter).mp forced_centers.1)
  have hp2 := hforced ((cachedForced_iff secondCenter).mp forced_centers.2.1)
  have hp3 := hforced ((cachedForced_iff thirdCenter).mp forced_centers.2.2)
  have h1 := near_lower hcore hsub hp1
  have h2 := near_lower hcore hsub hp2
  have h3 := near_lower hcore hsub hp3
  rw [center_deficits.1] at h1
  rw [center_deficits.2.1] at h2
  rw [center_deficits.2.2.1] at h3
  have h4 : (if fourthCenter ∈ selected then (17 : ℤ) else 0) ≤
      ((chosen ∩ near fourthCenter).card : ℤ) := by
    split_ifs with hp
    · have h4 := near_lower hcore hsub (Finset.mem_inter.mp hp).1
      rw [center_deficits.2.2.2] at h4
      exact_mod_cast h4
    · exact Int.natCast_nonneg _
  have hweighted : (387 : ℤ) ≤ ∑ q ∈ selected, coefficient q := by
    unfold coefficient
    simp only [← mem_near_iff]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hweight (pred : Point → Prop) [DecidablePred pred] (n : ℤ) :
        (∑ q ∈ selected, if pred q then n else 0) =
          n * ((selected.filter pred).card : ℤ) := by
      rw [← card_indicator selected pred, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      split_ifs <;> simp
    rw [hweight, hweight, card_indicator, card_indicator, hweight]
    change _ ≤ 17 * (( (chosen ∩ eligible).filter (fun q => q ∈ near firstCenter)).card : ℤ) +
      16 * (((chosen ∩ eligible).filter (fun q => q ∈ near secondCenter)).card : ℤ) + _ + _ - _
    rw [count_near_on_eligible chosen havoid firstCenter hnear1,
      count_near_on_eligible chosen havoid secondCenter hnear2,
      count_near_on_eligible chosen havoid thirdCenter hnear3,
      count_near_on_eligible chosen havoid fourthCenter hnear4]
    have hf : ((selected.filter fun q => q = fourthCenter).card : ℤ) =
        if fourthCenter ∈ selected then 1 else 0 := by
      rw [← card_indicator, singleton_indicator]
    rw [hf]
    by_cases hs : fourthCenter ∈ selected <;> simp only [hs, ite_true, ite_false] at h4 ⊢ <;> omega
  have hcard := sector_bound (selected := selected) (allowed := eligible) Finset.inter_subset_right
    hweighted excess_sum
  have hsect : selected ⊆ sectorSelected chosen := by
    intro q hq
    obtain ⟨hs,he⟩ := Finset.mem_inter.mp hq
    exact Finset.mem_filter.mpr ⟨hs,cover_in_sector q (Finset.mem_sdiff.mp he).1⟩
  have hle := Finset.card_le_card hsect
  omega

end RadiusSix
