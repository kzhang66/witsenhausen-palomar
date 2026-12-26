/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracEncoding
public import WitsBenchmark.PracCatFull

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Cutoff
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table
variable {u c s : ℝ} {p : Parameters}

set_option maxRecDepth 12000

def published : List ℕ := [71161001,69707426,68241602,66765930,65282740,63794291,62302769,60810279,59318854,57830442,56346912,54870052,53401564,51943072,50496111,49062137,47642520,46238550,44851434,43482297,42132186,40802068,39492833,38205295,36940194,35698198,34479903,33285838,32116464,30972179,29853318,28760155,27692909,26651740,25636758,24648020,23685538,22749274,21839150,20955045,20096800,19264218,18457071,17675097,16918003,16185473,15477161,14792701,14131704,13493763,12878454,12285336,11713956,11163848,10634536,10125537,9636358,9166502,8715468,8282751,7867845,7470244,7089440,6724930,6376210,6042783,5724153,5419832,5129335,4852185,4587913,4336055,4096156,3867771,3650463,3443803,3247373,3060765,2883579,2715428,2555934,2404727,2261453,2125763,1997323,1875806,1760897,1652292,1549696,1452826,1361408,1275178,1193881,1117274,1045122,977198,913288,853182,796682,743597,693746,646953,603054,561887,523303,487155,453308,421628,391992,364281,338383,314189,291599]
def cutoff (s : ℕ) := published[s-88]?.getD 0
def required (s : ℕ) := (cutoff s-1)/1000000

theorem rest_checked : ∀ i : Fin 84, cutoff (117+i.val) ≤ 32000000 := by decide +kernel

theorem safe_tail {s : ℕ} (hs : 117 ≤ s) (ht : s ≤ 200) : cutoff s ≤ 32000000 := by
  have h := rest_checked ⟨s-117,by omega⟩
  rw [show 117+(⟨s-117,by omega⟩:Fin 84).val=s by simp only;omega] at h
  exact h

open Route
def limitBin : State → ℕ
  | .coarse j => 17+j.val
  | .fine _ _ => 16

theorem boundBin (v : State) : 16 ≤ limitBin v := by
  cases v <;> simp only [limitBin] <;> omega

theorem price_of_type {v : State} {L U : Option ℝ} (ha : Encoded h a L U t v) :
    R h a < (limitBin v:ℝ)/100 := by
  cases v with
  | coarse j =>
    have ht := Int.lt_floor_add_one (100*R h a)
    rw [ha.2] at ht
    rw [limitBin];push_cast at ht ⊢;linarith
  | fine l r =>
    have hh : R h a < 0.16 := ha.1
    rw [limitBin];norm_num;linarith

end Wits.Gaussian.Local.Cutoff
