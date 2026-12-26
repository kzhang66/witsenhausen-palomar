/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.BWJ1A20
public import WitsBenchmark.BWJ0A13
public import WitsBenchmark.BWJ1A10
public import WitsBenchmark.BWJ0A10

@[expose] public section

-- V14StableNumericClosure.lean
section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Reference Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
open Geo.OuterTrial.FineGate
set_option maxHeartbeats 9000000
set_option maxRecDepth 50000
set_option autoImplicit false
set_option Elab.async false

theorem all_numeric_rows : Tables classical := by
  intro k i hi j hj
  cases k with
  | early =>
    refine ⟨?_,
      ((block1a10_test.sound (p:=classical) rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).sound hi hj (by norm_num) (by norm_num)),
      ((block2a10_test.sound (p:=classical) rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).sound hi hj (by norm_num) (by norm_num)),
      ((block3a10_test.sound (p:=classical) rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).sound hi hj (by norm_num) (by norm_num)),
      ((block4a10_test.sound (p:=classical) rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).sound hi hj (by norm_num) (by norm_num)),
      ((block5a10_test.sound (p:=classical) rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).sound hi hj (by norm_num) (by norm_num)),
      ((block6a10_test.sound (p:=classical) rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).sound hi hj (by norm_num) (by norm_num))⟩
    obtain ⟨v,w,hv,hw,he⟩ := block0a10_test
    exact ⟨v+w,.add (hv.sound rfl hi hj) (hw.sound rfl hi hj),he⟩
  | middle => exact (Adaptive.sound (p:=classical) (k:=.middle) ⟨block0a13_test,block1a13_test,block2a13_test,block3a13_test,block4a13_test,block5a13_test,block6a13_test⟩ rfl).corners hi hj
  | late => exact (Adaptive.sound (p:=classical) (k:=.late) ⟨block0a20_test,block1a20_test,block2a20_test,block3a20_test,block4a20_test,block5a20_test,block6a20_test⟩ rfl).corners hi hj

theorem later_from_passage {T : ℝ → ℝ} (ht : T ∈ classical.canonical)
    (h : Passage classical T) : LaterOnly classical T :=
  later_from_tables ht h all_numeric_rows

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
