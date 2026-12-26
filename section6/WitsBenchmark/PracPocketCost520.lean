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

theorem estimate520_130 : Estimate 0.520 0.130 0.420129 := by
  let o : Side := ⟨4.470,0.405,0.650,by norm_num,by norm_num,by norm_num⟩
  have ho : budget o 0.520 ≤ micro 37038 :=
    certified (s:=o) (by constructor <;> norm_num [mm,cfg520_130_0,o])
      (by norm_num) (by norm_num) (by norm_num [o]) bill520_130_0
  let i : Side := ⟨5.860,30.000,0.650,by norm_num,by norm_num,by norm_num⟩
  have hi : budget i 0.520 ≤ micro 2033 :=
    certified (s:=i) (by constructor <;> norm_num [mm,cfg520_130_1,i])
      (by norm_num) (by norm_num) (by norm_num [i]) bill520_130_1
  refine ⟨by norm_num,by norm_num,o,i,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try norm_num [o,i,max_def]
  all_goals unfold micro at ho hi
  all_goals norm_num [o,i] at ho hi
  all_goals linarith only [ho,hi]

theorem estimate520_260 : Estimate 0.520 0.260 0.362523 := by
  let o : Side := ⟨4.340,0.405,0.780,by norm_num,by norm_num,by norm_num⟩
  have ho : budget o 0.520 ≤ micro 92588 :=
    certified (s:=o) (by constructor <;> norm_num [mm,cfg520_260_0,o])
      (by norm_num) (by norm_num) (by norm_num [o]) bill520_260_0
  let i : Side := ⟨5.730,30.000,0.780,by norm_num,by norm_num,by norm_num⟩
  have hi : budget i 0.520 ≤ micro 4089 :=
    certified (s:=i) (by constructor <;> norm_num [mm,cfg520_260_1,i])
      (by norm_num) (by norm_num) (by norm_num [i]) bill520_260_1
  refine ⟨by norm_num,by norm_num,o,i,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try norm_num [o,i,max_def]
  all_goals unfold micro at ho hi
  all_goals norm_num [o,i] at ho hi
  all_goals linarith only [ho,hi]

end Wits.Gaussian.Local.Scatter.Narrow
