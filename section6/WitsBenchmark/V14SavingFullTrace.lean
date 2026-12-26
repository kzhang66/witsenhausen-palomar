/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingCluster00
public import WitsBenchmark.V14SavingCluster01
public import WitsBenchmark.V14SavingCluster02
public import WitsBenchmark.V14SavingCluster03
public import WitsBenchmark.V14SavingCluster04
public import WitsBenchmark.V14SavingCluster05
public import WitsBenchmark.V14SavingCluster06
public import WitsBenchmark.V14SavingCluster07
public import WitsBenchmark.V14SavingCluster08
public import WitsBenchmark.V14SavingCluster09
public import WitsBenchmark.V14SavingCluster10
public import WitsBenchmark.V14SavingCluster11
public import WitsBenchmark.V14SavingCluster12
public import WitsBenchmark.V14SavingCluster13
public import WitsBenchmark.V14SavingCluster14
public import WitsBenchmark.V14SavingCluster15
public import WitsBenchmark.V14SavingCluster16
public import WitsBenchmark.V14SavingPureCheckKnown11_F

@[expose] public section

noncomputable section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxRecDepth 64000
set_option maxHeartbeats 32000000
set_option Elab.async false

theorem verified (i : ℕ) (hi : i < 74) :
    Enforced (registered i).1 (registered i).2.1 (registered i).2.2 := by
  interval_cases i
  · exact charge0
  · exact charge1
  · exact charge2
  · exact charge3
  · exact charge4
  · exact charge5
  · exact charge6
  · exact charge7
  · exact charge8
  · exact charge9
  · exact charge10
  · exact charge11
  · exact charge12
  · exact charge13
  · exact charge14
  · exact charge15
  · exact charge16
  · exact charge17
  · exact charge18
  · exact charge19
  · exact charge20
  · exact charge21
  · exact charge22
  · exact charge23
  · exact charge24
  · exact charge25
  · exact charge26
  · exact charge27
  · exact charge28
  · exact charge29
  · exact charge30
  · exact charge31
  · exact charge32
  · exact charge33
  · exact charge34
  · exact charge35
  · exact charge36
  · exact charge37
  · exact charge38
  · exact charge39
  · exact charge40
  · exact charge41
  · exact charge42
  · exact charge43
  · exact charge44
  · exact charge45
  · exact charge46
  · exact charge47
  · exact charge48
  · exact charge49
  · exact charge50
  · exact charge51
  · exact charge52
  · exact charge53
  · exact charge54
  · exact charge55
  · exact charge56
  · exact charge57
  · exact charge58
  · exact charge59
  · exact charge60
  · exact charge61
  · exact charge62
  · exact charge63
  · exact charge64
  · exact charge65
  · exact charge66
  · exact charge67
  · exact charge68
  · exact charge69
  · exact charge70
  · exact charge71
  · exact charge72
  · exact charge73

theorem all_trace (n : ℕ) (hn : n < 11963) : TraceCap n := by
  have hf := known_through11963 n hn
  unfold known at hf
  obtain ⟨hi,he⟩ := of_decide_eq_true hf
  have hh := verified (atRow n) hi
  rw [he] at hh
  exact hh

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
