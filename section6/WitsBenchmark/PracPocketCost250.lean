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

theorem estimate250_250 : Estimate 0.250 0.250 0.851436 := by
  let o : Side := ⟨4.350,0.405,0.500,by norm_num,by norm_num,by norm_num⟩
  have ho : budget o 0.250 ≤ micro 22363 :=
    certified (s:=o) (by constructor <;> norm_num [mm,cfg250_250_0,o])
      (by norm_num) (by norm_num) (by norm_num [o]) bill250_250_0
  let i : Side := ⟨5.740,30.000,0.500,by norm_num,by norm_num,by norm_num⟩
  have hi : budget i 0.250 ≤ micro 1201 :=
    certified (s:=i) (by constructor <;> norm_num [mm,cfg250_250_1,i])
      (by norm_num) (by norm_num) (by norm_num [i]) bill250_250_1
  refine ⟨by norm_num,by norm_num,o,i,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try norm_num [o,i,max_def]
  all_goals unfold micro at ho hi
  all_goals norm_num [o,i] at ho hi
  all_goals linarith only [ho,hi]

end Wits.Gaussian.Local.Scatter.Narrow
