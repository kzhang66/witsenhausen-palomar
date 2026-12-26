/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.BWPocketBill450_450_0_M
public import WitsBenchmark.BWPocketBill173_173_0_M
public import WitsBenchmark.PracPocketProof

@[expose] public section

noncomputable section
namespace Wits.Gaussian.Local.Scatter.Narrow
set_option maxHeartbeats 3400000
set_option maxRecDepth 6300

def InnerEstimate (w k : ℝ) :=
  0 < w ∧ w ≤ 0.52 ∧ ∃ i : Side,
  i.dist=5.67-w ∧ i.ratio=2.6 ∧ i.back=2*w ∧
  k ≤ 1-2*w^2-(budget i w+budget i w)

theorem inner520 : InnerEstimate 0.52 0.432766 := by
  let i : Side := ⟨5.15,2.6,1.04,by norm_num,by norm_num,by norm_num⟩
  have hi : budget i 0.52 ≤ micro 13217 :=
    certified (s:=i) (by constructor <;> norm_num [mm,cfg520_520_2,i])
      (by norm_num) (by norm_num) (by norm_num [i]) bill520_520_2
  refine ⟨by norm_num,by norm_num,i,?_,?_,?_,?_⟩
  all_goals norm_num [i,micro] at hi ⊢
  linarith only [hi]

theorem inner360 : InnerEstimate 0.36 0.736782 := by
  let i : Side := ⟨5.31,2.6,0.72,by norm_num,by norm_num,by norm_num⟩
  have hi : budget i 0.36 ≤ micro 2009 :=
    certified (s:=i) (by constructor <;> norm_num [mm,cfg360_360_2,i])
      (by norm_num) (by norm_num) (by norm_num [i]) bill360_360_2
  refine ⟨by norm_num,by norm_num,i,?_,?_,?_,?_⟩
  all_goals norm_num [i,micro] at hi ⊢
  linarith only [hi]

theorem inner250 : InnerEstimate 0.25 0.873768 := by
  let i : Side := ⟨5.42,2.6,0.5,by norm_num,by norm_num,by norm_num⟩
  have hi : budget i 0.25 ≤ micro 616 :=
    certified (s:=i) (by constructor <;> norm_num [mm,cfg250_250_2,i])
      (by norm_num) (by norm_num) (by norm_num [i]) bill250_250_2
  refine ⟨by norm_num,by norm_num,i,?_,?_,?_,?_⟩
  all_goals norm_num [i,micro] at hi ⊢
  linarith only [hi]

theorem inner190 : InnerEstimate 0.19 0.92712 := by
  let i : Side := ⟨5.48,2.6,0.38,by norm_num,by norm_num,by norm_num⟩
  have hi : budget i 0.19 ≤ micro 340 :=
    certified (s:=i) (by constructor <;> norm_num [mm,cfg190_190_2,i])
      (by norm_num) (by norm_num) (by norm_num [i]) bill190_190_2
  refine ⟨by norm_num,by norm_num,i,?_,?_,?_,?_⟩
  all_goals norm_num [i,micro] at hi ⊢
  linarith only [hi]

theorem inner173 : InnerEstimate 0.173 0.939562 := by
  let i : Side := ⟨5.497,2.6,0.346,by norm_num,by norm_num,by norm_num⟩
  have hi : budget i 0.173 ≤ micro 290 :=
    certified (s:=i) (by constructor <;> norm_num [mm,cfg173_173_2,i])
      (by norm_num) (by norm_num) (by norm_num [i]) bill173_173_2
  refine ⟨by norm_num,by norm_num,i,?_,?_,?_,?_⟩
  all_goals norm_num [i,micro] at hi ⊢
  linarith only [hi]

end Wits.Gaussian.Local.Scatter.Narrow
