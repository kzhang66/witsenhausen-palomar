/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoPriced
public import WitsBenchmark.V14GeoObsRegistry

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {x y z l u a b q r v t d e : ℝ} {p : Parameters}
variable {i j k n m : ℕ}

def cutDigit (k : ℕ) := decide (
  2210000000000000 + (stagePrice (40+k) 167 + obsWord k) ≤ sumMoney (40+k) 167 cSquare ∧
  1510000000000000 + (stagePrice (40+k) 167 + obsWord k) ≤ sumMoney (40+k) 167 (fSquare 167))

theorem cutEight : inspectAll cutDigit 8 = true := by decide +kernel

theorem two_rows (hp : p.σ=5) (hQ : TailOK) (hs : SheetVerified) (hi : 40 ≤ i)
    (hi' : i ≤ 113) (hc : cutDigit (i-40)=true) (ho : obsCheck (i-40)=true) :
    0.0220 ≤ tableDelta p i 167 cutValues 0 ∧
    0.0150 ≤ tableDelta p i 167 (farValues 167) 0 := by
  rw [cutDigit,Nat.add_sub_of_le hi,decide_eq_true_eq] at hc
  rw [obsCheck,Nat.add_sub_of_le hi,decide_eq_true_eq] at ho
  rw [← ho] at hc
  have h1 := real_from_digits (x:=0.0220) hp hQ hs hi hi' (by decide : 60 ≤ 167)
    le_rfl cut_ready old_correct (fun n _ => c_lower n)
    (by norm_num [tableBase,prec] : ((2210000000000000:ℕ):ℝ)=tableBase*(0.0220+0.0001)) hc.1
  have h2 := real_from_digits (x:=0.0150) hp hQ hs hi hi' (by decide : 60 ≤ 167)
    le_rfl cut_ready old_correct (fun n _ => f_lower 167 n)
    (by norm_num [tableBase,prec] : ((1510000000000000:ℕ):ℝ)=tableBase*(0.0150+0.0001)) hc.2
  simp only [Nat.cast_ofNat] at h1 h2
  exact ⟨h1,h2⟩

end Wits.Gaussian.V14.Geo
