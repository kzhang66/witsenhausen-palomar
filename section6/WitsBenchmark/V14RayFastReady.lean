/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14RayFastObs005_M
public import WitsBenchmark.V14RayFastBase0_M

@[expose] public section

set_option maxHeartbeats 50000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem ready : Ready := by
  refine ⟨(join (join (join bell00 bell01) (join bell02 bell03)) (join (join bell04 bell05) (join bell06 (join bell07 bell08)))),?_⟩
  intro i
  cases i
  · exact ⟨base0,(join (join (join obs000 obs001) (join obs002 (join obs003 obs004))) (join (join obs005 obs006) (join obs007 (join obs008 obs009))))⟩
  exact ⟨base1,(join (join (join obs100 obs101) (join obs102 (join obs103 obs104))) (join (join obs105 obs106) (join obs107 (join obs108 obs109))))⟩
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
