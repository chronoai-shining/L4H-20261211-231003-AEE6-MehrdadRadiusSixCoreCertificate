import RadiusSix.ForcedRows

namespace RadiusSix

theorem forcedPoints_card : forcedPoints.card = 4392 := by
  rw [forcedPoints_card_eq]
  decide +kernel

end RadiusSix
