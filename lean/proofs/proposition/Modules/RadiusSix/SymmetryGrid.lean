import RadiusSix.TotalBound

namespace RadiusSix

private def extent (y : ℕ) : ℤ :=
  if y ≤ 96 then rowCuts[y+96]!.right else -1

private theorem extent_adjacent : ∀ y : Fin 96, extent (y.val + 1) ≤ extent y.val := by
  decide +kernel

private theorem extent_nonneg : ∀ y : Fin 97, 0 ≤ extent y.val := by
  decide +kernel

private theorem extent_endpoint : ∀ y : Fin 97,
    (y.val : ℤ) ≤ extent (extent y.val).toNat ∧
      extent ((extent y.val).toNat + 1) < (y.val : ℤ) := by
  decide +kernel

private theorem extent_antitone : Antitone extent := by
  apply antitone_nat_of_succ_le
  intro y
  by_cases h : y < 96
  · exact extent_adjacent ⟨y,h⟩
  by_cases h' : y ≤ 96
  · have he := extent_nonneg ⟨y,by omega⟩
    change 0 ≤ extent y at he
    rw [extent, ite_eq_right (by omega)]
    exact (by omega)
  · simp [extent, h', show ¬y+1 ≤ 96 by omega]

private theorem extent_swap (x y : ℕ) (hy : y ≤ 96) :
    (x : ℤ) ≤ extent y ↔ (y : ℤ) ≤ extent x := by
  obtain ⟨hleft,hright⟩ := extent_endpoint ⟨y,by omega⟩
  change (y : ℤ) ≤ extent (extent y).toNat at hleft
  change extent ((extent y).toNat + 1) < (y : ℤ) at hright
  constructor
  · intro h
    exact hleft.trans (extent_antitone (by omega))
  · intro h
    by_contra! hxy
    have hle : (extent y).toNat + 1 ≤ x := by
      have hn : 0 ≤ extent y := extent_nonneg ⟨y,by omega⟩
      change 0 ≤ extent y at hn
      omega
    exact (not_lt_of_ge (h.trans (extent_antitone hle))) hright

private def axisRowAgrees (y : Fin 193) : Prop :=
  (cutAt y).left = -(cutAt y).right ∧ (cutAt y).right = extent (rowY y).natAbs

private instance (y : Fin 193) : Decidable (axisRowAgrees y) := by
  unfold axisRowAgrees
  infer_instance

private theorem axis_rows_agree : ∀ y, axisRowAgrees y := by decide +kernel

private theorem grid_characterization (p : Point) :
    gridCondition p ↔ p.1.natAbs ≤ 96 ∧ p.2.natAbs ≤ 96 ∧
      (p.1.natAbs : ℤ) ≤ extent p.2.natAbs := by
  have hx : p.1.natAbs ≤ 96 ↔ -96 ≤ p.1 ∧ p.1 ≤ 96 := by omega
  have hy : p.2.natAbs ≤ 96 ↔ -96 ≤ p.2 ∧ p.2 ≤ 96 := by omega
  rw [hx, hy, gridCondition, availableAt]
  by_cases hb : -96 ≤ p.2 ∧ p.2 ≤ 96
  · let y : Fin 193 := ⟨(p.2+96).toNat, by omega⟩
    have hym : rowY y = p.2 := by unfold rowY y; dsimp; omega
    obtain ⟨hl,hr⟩ := axis_rows_agree y
    change (_ ∧ _ ∧ _ ∧ _ ∧ (cutAt y).left ≤ p.1 ∧ p.1 ≤ (cutAt y).right) ↔ _
    rw [hl, hr, hym]
    have hbound : (p.1.natAbs : ℤ) ≤ extent p.2.natAbs ↔
        -extent p.2.natAbs ≤ p.1 ∧ p.1 ≤ extent p.2.natAbs := by omega
    rw [hbound]
    exact ⟨fun ⟨hx1,hx2,hy1,hy2,hl,hr⟩ => ⟨⟨hx1,hx2⟩,⟨hy1,hy2⟩,hl,hr⟩,
      fun ⟨⟨hx1,hx2⟩,⟨hy1,hy2⟩,hl,hr⟩ => ⟨hx1,hx2,hy1,hy2,hl,hr⟩⟩
  · exact ⟨fun h => (hb ⟨h.2.2.1,h.2.2.2.1⟩).elim,
      fun h => (hb h.2.1).elim⟩

theorem grid_symmetry (i : SymmetryIndex) (p : Point) :
    gridCondition (symAt i p) ↔ gridCondition p := by
  rcases i with ⟨sw,sx,sy⟩
  rw [grid_characterization, grid_characterization]
  cases sw <;> cases sx <;> cases sy <;>
    simp only [symAt, symmetryEmb, Function.Embedding.coeFn_mk, symmetry, reflect,
      Bool.false_eq_true, ite_true, ite_false, Int.natAbs_neg]
  all_goals
    constructor
    · rintro ⟨hy,hx,hab⟩
      exact ⟨hx,hy,(extent_swap p.1.natAbs p.2.natAbs hy).mpr hab⟩
    · rintro ⟨hx,hy,hab⟩
      exact ⟨hy,hx,(extent_swap p.1.natAbs p.2.natAbs hy).mp hab⟩

end RadiusSix
