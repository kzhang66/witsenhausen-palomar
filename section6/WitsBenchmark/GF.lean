/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.GE
public import WitsBenchmark.B4_M

@[expose] public section

/-! Lane D: the final statements. -/
namespace PanPlan
theorem row_layer : RowLayer := fun D g p rows Ss shift Ts ps Ds V hst hD hF hR hG hV hS hl hs hh =>
  have h := row_layerN D g p rows Ss shift Ts ps Ds V hst hD hF hR hG hV hS hl hs hh
  ⟨h.nodes,h.strip,h.jump,h.free⟩
theorem force_layer_ok : ForceLayer := force_layer
end PanPlan
