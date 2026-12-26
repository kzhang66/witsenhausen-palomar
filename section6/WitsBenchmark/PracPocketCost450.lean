/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracPocketProof
public import WitsBenchmark.PracPocketCurvature
public import WitsBenchmark.BWPocketBill173_173_0_M
public import WitsBenchmark.BWPocketBill450_450_0_M

@[expose] public section

noncomputable section
namespace Wits.Gaussian.Local.Scatter.Narrow
set_option maxHeartbeats 3000000
set_option maxRecDepth 6400

theorem estimate450_225 : Estimate 0.450 0.225 0.543603 := by
  let o : Side := ⟨4.375,0.405,0.675,by norm_num,by norm_num,by norm_num⟩
  have ho : budget o 0.450 ≤ micro 48972 :=
    certified (s:=o) (by constructor <;> norm_num [mm,cfg450_225_0,o])
      (by norm_num) (by norm_num) (by norm_num [o]) bill450_225_0
  let i : Side := ⟨5.765,30.000,0.675,by norm_num,by norm_num,by norm_num⟩
  have hi : budget i 0.450 ≤ micro 2425 :=
    certified (s:=i) (by constructor <;> norm_num [mm,cfg450_225_1,i])
      (by norm_num) (by norm_num) (by norm_num [i]) bill450_225_1
  refine ⟨by norm_num,by norm_num,o,i,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try norm_num [o,i,max_def]
  all_goals unfold micro at ho hi
  all_goals norm_num [o,i] at ho hi
  all_goals linarith only [ho,hi]

theorem estimate450_450 : Estimate 0.450 0.450 0.348291 := by
  let o : Side := ⟨4.200,0.405,0.900,by norm_num,by norm_num,by norm_num⟩
  have ho : budget o 0.450 ≤ micro 238560 :=
    certified (s:=o) (by constructor <;> norm_num [mm,cfg450_450_0,o])
      (by norm_num) (by norm_num) (by norm_num [o]) bill450_450_0
  let i : Side := ⟨5.540,30.000,0.900,by norm_num,by norm_num,by norm_num⟩
  have hi : budget i 0.450 ≤ micro 8149 :=
    certified (s:=i) (by constructor <;> norm_num [mm,cfg450_450_1,i])
      (by norm_num) (by norm_num) (by norm_num [i]) bill450_450_1
  refine ⟨by norm_num,by norm_num,o,i,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try norm_num [o,i,max_def]
  all_goals unfold micro at ho hi
  all_goals norm_num [o,i] at ho hi
  all_goals linarith only [ho,hi]

end Wits.Gaussian.Local.Scatter.Narrow
