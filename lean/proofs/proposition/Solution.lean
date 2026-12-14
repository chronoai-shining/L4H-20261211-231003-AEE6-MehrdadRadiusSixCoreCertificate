import Target
import RadiusSix.ForcedSymmetry
import RadiusSix.PeelCertificate

def radiusSixTranslate (translation : RadiusSix.Point) : RadiusSix.Point ↪ RadiusSix.Point where
  toFun p := RadiusSix.centered (p.1 - translation.1, p.2 - translation.2)
  inj' := by
    intro p q h
    apply Prod.ext
    · have hx := congrArg Prod.fst h
      dsimp [RadiusSix.centered] at hx
      omega
    · have hy := congrArg Prod.snd h
      dsimp [RadiusSix.centered] at hy
      omega

theorem radiusSixTranslate_neighbor (translation p q : RadiusSix.Point) :
    radiusSixTranslate translation q ∈ RadiusSix.ball (radiusSixTranslate translation p) ↔
      (q.1 - p.1).natAbs ≤ 6 ∧ (q.2 - p.2).natAbs ≤ 6 := by
  rw [RadiusSix.mem_ball]
  change
    (p.1 - translation.1 - 96 - 6 ≤ q.1 - translation.1 - 96 ∧
      q.1 - translation.1 - 96 ≤ p.1 - translation.1 - 96 + 6 ∧
      p.2 - translation.2 - 3 - 6 ≤ q.2 - translation.2 - 3 ∧
      q.2 - translation.2 - 3 ≤ p.2 - translation.2 - 3 + 6) ↔ _
  omega

theorem wishpool_solution : wishpool_target_prop := by
  intro translation S hnonempty hhull hdegree
  change ∀ p ∈ S, RadiusSix.inHull (p.1 - translation.1, p.2 - translation.2) at hhull
  let move := radiusSixTranslate translation
  let chosen := S.map move
  have hcore : RadiusSix.IsCore 85 RadiusSix.ball chosen := by
    constructor
    · exact hnonempty.map
    · intro u hu
      obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hu
      have heq : chosen ∩ RadiusSix.ball (move p) =
          (S.filter fun q => (q.1 - p.1).natAbs ≤ 6 ∧ (q.2 - p.2).natAbs ≤ 6).map move := by
        ext v
        constructor
        · intro hv
          obtain ⟨hvS,hvBall⟩ := Finset.mem_inter.mp hv
          obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hvS
          exact Finset.mem_map.mpr ⟨q,Finset.mem_filter.mpr
            ⟨hq,(radiusSixTranslate_neighbor translation p q).mp hvBall⟩,rfl⟩
        · intro hv
          obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hv
          obtain ⟨hqS,hqBall⟩ := Finset.mem_filter.mp hq
          exact Finset.mem_inter.mpr ⟨Finset.mem_map.mpr ⟨q,hqS,rfl⟩,
            (radiusSixTranslate_neighbor translation p q).mpr hqBall⟩
      rw [heq, Finset.card_map]
      exact hdegree p hp
  have hgrid : ∀ q ∈ chosen, RadiusSix.gridCondition q := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hq
    exact RadiusSix.centered_available_box (hhull p hp)
  have hrows : ∀ q ∈ chosen, ∃ x y : Fin 193,
      q = RadiusSix.gridPoint x y ∧ RadiusSix.inRow (RadiusSix.gridPoint x y) y := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hq
    exact RadiusSix.grid_covers_hull _ (hhull p hp)
  have hseed := RadiusSix.seed_mem_of_checked_rows hcore hrows RadiusSix.checked_peel_rows
  have hforced := RadiusSix.forcedPoints_subset hcore hgrid hseed
  have hcard := RadiusSix.total_bound hcore hgrid hforced
    (fun i q => (RadiusSix.grid_symmetry i q).mpr) RadiusSix.cachedForced_symmetry
  simpa only [chosen, Finset.card_map] using hcard
