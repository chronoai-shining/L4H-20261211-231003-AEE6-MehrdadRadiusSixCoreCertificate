import RadiusSix.Sector
import RadiusSix.Symmetry

namespace RadiusSix

open scoped BigOperators

abbrev SymmetryIndex := Bool × Bool × Bool

def symAt (i : SymmetryIndex) : Point ↪ Point :=
  symmetryEmb i.1 i.2.1 i.2.2

theorem symAt_in_sector_unique (i j : SymmetryIndex) (p : Point)
    (hi : sector (symAt i p)) (hj : sector (symAt j p)) : i = j := by
  rcases i with ⟨a,b,c⟩
  rcases j with ⟨d,e,f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    first
    | rfl
    | simp [symAt, symmetryEmb, symmetry, reflect, sector] at hi hj
      omega

theorem core_map (i : SymmetryIndex) {chosen : Finset Point}
    (h : IsCore 85 ball chosen) : IsCore 85 ball (chosen.map (symAt i)) := by
  constructor
  · obtain ⟨p,hp⟩ := h.1
    exact ⟨symAt i p,Finset.mem_map.mpr ⟨p,hp,rfl⟩⟩
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hq
    have hb : (ball p).map (symAt i) = ball (symAt i p) :=
      ball_map_symmetry i.1 i.2.1 i.2.2 p
    rw [← hb, ← Finset.map_inter, Finset.card_map]
    exact h.2 p hp

private theorem symAt_surjective (i : SymmetryIndex) : Function.Surjective (symAt i) := by
  rcases i with ⟨sw,sx,sy⟩
  intro q
  cases sw <;> cases sx <;> cases sy
  · exact ⟨q,rfl⟩
  · exact ⟨(q.1,-q.2),by simp [symAt,symmetryEmb,symmetry,reflect]⟩
  · exact ⟨(-q.1,q.2),by simp [symAt,symmetryEmb,symmetry,reflect]⟩
  · exact ⟨(-q.1,-q.2),by simp [symAt,symmetryEmb,symmetry,reflect]⟩
  · exact ⟨(q.2,q.1),by simp [symAt,symmetryEmb,symmetry,reflect]⟩
  · exact ⟨(-q.2,q.1),by simp [symAt,symmetryEmb,symmetry,reflect]⟩
  · exact ⟨(q.2,-q.1),by simp [symAt,symmetryEmb,symmetry,reflect]⟩
  · exact ⟨(-q.2,-q.1),by simp [symAt,symmetryEmb,symmetry,reflect]⟩

def sectorClass (i : SymmetryIndex) (chosen : Finset Point) : Finset Point :=
  chosen.filter fun p => sector (symAt i p) ∧ ¬ cachedForced p

theorem total_bound {chosen : Finset Point} (hcore : IsCore 85 ball chosen)
    (hgrid : ∀ q ∈ chosen, gridCondition q)
    (hforced : forcedPoints ⊆ chosen)
    (hgrid_sym : ∀ i q, gridCondition q → gridCondition (symAt i q))
    (hforced_sym : ∀ i q, cachedForced (symAt i q) ↔ cachedForced q) :
    4560 ≤ chosen.card := by
  have hclass (i : SymmetryIndex) : 21 ≤ (sectorClass i chosen).card := by
    let moved := chosen.map (symAt i)
    have hsub : ∀ q ∈ moved, gridCondition q := by
      intro q hq
      obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hq
      exact hgrid_sym i p (hgrid p hp)
    have hf : forcedPoints ⊆ moved := by
      intro q hq
      obtain ⟨p,rfl⟩ := symAt_surjective i q
      have hc := (hforced_sym i p).mp ((cachedForced_iff _).mpr hq)
      exact Finset.mem_map.mpr ⟨p,hforced ((cachedForced_iff _).mp hc),rfl⟩
    have hbound := sector_at_least_twenty_one (core_map i hcore) hsub hf
    have heq : (sectorClass i chosen).map (symAt i) = sectorSelected moved := by
      unfold sectorClass sectorSelected moved
      rw [Finset.filter_map]
      apply congrArg (fun z : Finset Point => z.map (symAt i))
      apply Finset.filter_congr
      intro p _
      simp [coveredOptional,hforced_sym]
    rw [← heq,Finset.card_map] at hbound
    exact hbound
  let allSectors := (Finset.univ : Finset SymmetryIndex).biUnion (fun i => sectorClass i chosen)
  have hd : ((Finset.univ : Finset SymmetryIndex) : Set SymmetryIndex).PairwiseDisjoint
      (fun i => sectorClass i chosen) := by
    intro i _ j _ hne
    apply Finset.disjoint_left.mpr
    intro p hi hj
    exact hne (symAt_in_sector_unique i j p
      (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hj).2.1)
  have hall : 168 ≤ allSectors.card := by
    unfold allSectors
    rw [Finset.card_biUnion hd]
    calc
      _ = ∑ _ : SymmetryIndex, 21 := by decide
      _ ≤ _ := Finset.sum_le_sum (fun i _ => hclass i)
  have hsub : allSectors ⊆ chosen := by
    intro p hp
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hp
    exact (Finset.mem_filter.mp hi).1
  have hdis : Disjoint forcedPoints allSectors := by
    apply Finset.disjoint_left.mpr
    intro p hf hs
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hs
    exact (Finset.mem_filter.mp hi).2.2 ((cachedForced_iff _).mpr hf)
  have hcard := Finset.card_le_card (Finset.union_subset hforced hsub)
  rw [Finset.card_union_of_disjoint hdis, forcedPoints_card] at hcard
  omega

end RadiusSix
