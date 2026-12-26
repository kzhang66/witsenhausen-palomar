/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracPocketProof
public import WitsBenchmark.PracPocketCurvature
public import WitsBenchmark.BWPocketBill450_450_0_M

@[expose] public section

noncomputable section
namespace Wits.Gaussian.Local.Scatter.Narrow
set_option maxHeartbeats 3000000
set_option maxRecDepth 6400

theorem estimate500_125 : Estimate 0.500 0.125 0.466089 := by
  let o : Side := ⟨4.475,0.405,0.625,by norm_num,by norm_num,by norm_num⟩
  have ho : budget o 0.500 ≤ micro 32113 :=
    certified (s:=o) (by constructor <;> norm_num [mm,cfg500_125_0,o])
      (by norm_num) (by norm_num) (by norm_num [o]) bill500_125_0
  let i : Side := ⟨5.865,30.000,0.625,by norm_num,by norm_num,by norm_num⟩
  have hi : budget i 0.500 ≤ micro 1798 :=
    certified (s:=i) (by constructor <;> norm_num [mm,cfg500_125_1,i])
      (by norm_num) (by norm_num) (by norm_num [i]) bill500_125_1
  refine ⟨by norm_num,by norm_num,o,i,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try norm_num [o,i,max_def]
  all_goals unfold micro at ho hi
  all_goals norm_num [o,i] at ho hi
  all_goals linarith only [ho,hi]

theorem estimate500_250 : Estimate 0.500 0.250 0.419867 := by
  let o : Side := ⟨4.350,0.405,0.750,by norm_num,by norm_num,by norm_num⟩
  have ho : budget o 0.500 ≤ micro 76621 :=
    certified (s:=o) (by constructor <;> norm_num [mm,cfg500_250_0,o])
      (by norm_num) (by norm_num) (by norm_num [o]) bill500_250_0
  let i : Side := ⟨5.740,30.000,0.750,by norm_num,by norm_num,by norm_num⟩
  have hi : budget i 0.500 ≤ micro 3512 :=
    certified (s:=i) (by constructor <;> norm_num [mm,cfg500_250_1,i])
      (by norm_num) (by norm_num) (by norm_num [i]) bill500_250_1
  refine ⟨by norm_num,by norm_num,o,i,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try norm_num [o,i,max_def]
  all_goals unfold micro at ho hi
  all_goals norm_num [o,i] at ho hi
  all_goals linarith only [ho,hi]

theorem estimate500_375 : Estimate 0.500 0.375 0.270304 := by
  let o : Side := ⟨4.225,0.405,0.875,by norm_num,by norm_num,by norm_num⟩
  have ho : budget o 0.500 ≤ micro 222785 :=
    certified (s:=o) (by constructor <;> norm_num [mm,cfg500_375_0,o])
      (by norm_num) (by norm_num) (by norm_num [o]) bill500_375_0
  let i : Side := ⟨5.615,30.000,0.875,by norm_num,by norm_num,by norm_num⟩
  have hi : budget i 0.500 ≤ micro 6911 :=
    certified (s:=i) (by constructor <;> norm_num [mm,cfg500_375_1,i])
      (by norm_num) (by norm_num) (by norm_num [i]) bill500_375_1
  refine ⟨by norm_num,by norm_num,o,i,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try norm_num [o,i,max_def]
  all_goals unfold micro at ho hi
  all_goals norm_num [o,i] at ho hi
  all_goals linarith only [ho,hi]

end Wits.Gaussian.Local.Scatter.Narrow
