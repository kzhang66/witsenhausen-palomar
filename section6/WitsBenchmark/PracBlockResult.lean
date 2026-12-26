/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracBlockRead
public import WitsBenchmark.PracBlockGrid
public import WitsBenchmark.PracBlockJoin
public import WitsBenchmark.PracRuleThree

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 4000000
set_option maxRecDepth 1800
set_option exponentiation.threshold 1600
variable {a b c d e i j k m n p q r t u v w x y z : ℕ} {dir : Bool}

variable {cs : List Piece}

theorem density_sum (hc : Checked cs) (hi : InRange cs) :
    (portion (totalD (psOf cs)) 0 174720:ℤ) = (statement cs).kept := by
  simp only [statement,accumulate,account,keptMass]
  rw [← show wts cs = computedRows (massI cs) (signalI cs) from rfl]
  exact sum_physical (v:=totalD (psOf cs)) (g:=fun z => ∑ i, wts cs z i)
    (read_d hc hi) (by simp only [wts_last hi,Finset.sum_const_zero])

theorem second_sum (hc : Checked cs) (hi : InRange cs) :
    (portion (totalE (psOf cs)) 0 174720:ℤ) = (statement cs).second := by
  have he := sum_physical (g:=fun z => imom (wts cs z) (signalI cs) 2)
    (read_e hc hi) (by simp [imom,wts_last hi])
  rw [he]
  change _ = secondI (wts cs) (signalI cs)
  simp only [secondI,imom,Finset.sum_mul]
  exact Finset.sum_comm

theorem projection_sum (hc : Checked cs) (hi : InRange cs) :
    (portion (totalP (psOf cs)) 0 174720:ℤ) = (statement cs).projected := by
  simp only [statement,accumulate,account,projectedI]
  rw [← show wts cs = computedRows (massI cs) (signalI cs) from rfl]
  exact sum_physical (v:=totalP (psOf cs)) (g:=fun z => imom (wts cs z) (signalI cs) 1 ^ 2 /
    imom (wts cs z) (signalI cs) 0) (read_p hc hi) (by simp [imom,wts_last hi])

theorem account_from_blocks {s f : ℕ} {a : Account}
    (hc : Checked cs) (hi : InRange cs)
    (hv : Answers (psOf cs) 0 174720 d s f)
    (hd : (d:ℤ) = a.kept) (hs : (s:ℤ) = a.second) (hf : (f:ℤ) = a.projected) :
    Three (statement cs) a := by
  rw [hv.density,density_sum hc hi] at hd
  rw [hv.second,second_sum hc hi] at hs
  rw [hv.proj,projection_sum hc hi] at hf
  exact ⟨hd,hs,hf⟩

end Wits.Gaussian.Reference.Rule.Block
