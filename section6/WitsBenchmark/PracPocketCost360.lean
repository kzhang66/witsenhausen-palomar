/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracPocketProof
public import WitsBenchmark.PracPocketCurvature
public import WitsBenchmark.BWPocketBill173_173_0_M

@[expose] public section

noncomputable section
namespace Wits.Gaussian.Local.Scatter.Narrow
set_option maxHeartbeats 3000000
set_option maxRecDepth 6400

theorem estimate360_360 : Estimate 0.360 0.360 0.656590 := by
  let o : Side := ⟨4.240,0.405,0.720,by norm_num,by norm_num,by norm_num⟩
  have ho : budget o 0.360 ≤ micro 80883 :=
    certified (s:=o) (by constructor <;> norm_num [mm,cfg360_360_0,o])
      (by norm_num) (by norm_num) (by norm_num [o]) bill360_360_0
  let i : Side := ⟨5.630,30.000,0.720,by norm_num,by norm_num,by norm_num⟩
  have hi : budget i 0.360 ≤ micro 3327 :=
    certified (s:=i) (by constructor <;> norm_num [mm,cfg360_360_1,i])
      (by norm_num) (by norm_num) (by norm_num [i]) bill360_360_1
  refine ⟨by norm_num,by norm_num,o,i,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try norm_num [o,i,max_def]
  all_goals unfold micro at ho hi
  all_goals norm_num [o,i] at ho hi
  all_goals linarith only [ho,hi]

end Wits.Gaussian.Local.Scatter.Narrow
