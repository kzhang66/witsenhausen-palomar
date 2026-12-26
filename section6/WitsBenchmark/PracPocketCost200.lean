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

theorem estimate200_200 : Estimate 0.200 0.200 0.906500 := by
  let o : Side := ⟨4.400,0.405,0.400,by norm_num,by norm_num,by norm_num⟩
  have ho : budget o 0.200 ≤ micro 12725 :=
    certified (s:=o) (by constructor <;> norm_num [mm,cfg200_200_0,o])
      (by norm_num) (by norm_num) (by norm_num [o]) bill200_200_0
  let i : Side := ⟨5.790,30.000,0.400,by norm_num,by norm_num,by norm_num⟩
  have hi : budget i 0.200 ≤ micro 775 :=
    certified (s:=i) (by constructor <;> norm_num [mm,cfg200_200_1,i])
      (by norm_num) (by norm_num) (by norm_num [i]) bill200_200_1
  refine ⟨by norm_num,by norm_num,o,i,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try norm_num [o,i,max_def]
  all_goals unfold micro at ho hi
  all_goals norm_num [o,i] at ho hi
  all_goals linarith only [ho,hi]

end Wits.Gaussian.Local.Scatter.Narrow
