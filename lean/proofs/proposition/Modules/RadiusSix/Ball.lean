import RadiusSix.Peeling

namespace RadiusSix

open scoped BigOperators

theorem mem_ball (p q : Point) :
    q ∈ ball p ↔ p.1 - 6 ≤ q.1 ∧ q.1 ≤ p.1 + 6 ∧
      p.2 - 6 ≤ q.2 ∧ q.2 ≤ p.2 + 6 := by
  simp only [ball, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨a,b⟩,rfl⟩
    have ha := a.isLt
    have hb := b.isLt
    change p.1 - 6 ≤ p.1 + (a.val : ℤ) - 6 ∧
      p.1 + (a.val : ℤ) - 6 ≤ p.1 + 6 ∧
      p.2 - 6 ≤ p.2 + (b.val : ℤ) - 6 ∧
      p.2 + (b.val : ℤ) - 6 ≤ p.2 + 6
    omega
  · rintro ⟨hxL,hxR,hyL,hyR⟩
    let a : Fin 13 := ⟨(q.1 - p.1 + 6).toNat, by omega⟩
    let b : Fin 13 := ⟨(q.2 - p.2 + 6).toNat, by omega⟩
    refine ⟨(a,b), Prod.ext ?_ ?_⟩
    · change p.1 + (((q.1 - p.1 + 6).toNat : ℕ) : ℤ) - 6 = q.1
      omega
    · change p.2 + (((q.2 - p.2 + 6).toNat : ℕ) : ℤ) - 6 = q.2
      omega

theorem ball_as_product (p : Point) :
    ball p = Finset.Icc (p.1 - 6) (p.1 + 6) ×ˢ Finset.Icc (p.2 - 6) (p.2 + 6) := by
  ext q
  rcases q with ⟨x,y⟩
  simp only [mem_ball, Finset.mem_product, Finset.mem_Icc]
  tauto

end RadiusSix
