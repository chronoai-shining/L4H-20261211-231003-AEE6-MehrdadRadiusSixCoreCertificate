import RadiusSix.SectorData

namespace RadiusSix

open scoped BigOperators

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
