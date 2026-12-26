/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracChainOpposite

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Chain
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table Route Marked Location Cutoff
variable {p : Parameters} {u v : Vertex} {P : Program} {S : Finset ℝ} {V : ℝ → Vertex}

variable {U W : Finset ℤ}

theorem kind_mirror (v : Vertex) : (mirror v).kind=reverseState v.kind := rfl

theorem mass_mirror (v : Vertex) : massKey (mirror v)=massKey v := by
  rw [massKey,massKey,kind_mirror,mirror_at]
  cases v.kind with
  | coarse j => rfl
  | fine l r => exact state_opposite _ _ _

theorem abs_mirror (k i : ℤ) : (-k - -i).natAbs=(k-i).natAbs := by
  rw [show -k - -i = -(k-i) by omega,Int.natAbs_neg]

theorem dist_mirror (k i : ℤ) : |-k - -i|=|k-i| := by
  rw [show -k - -i = -(k-i) by omega,abs_neg]

theorem price_flip (i k : ℤ) : vertexTerm (-i) (-k)=vertexTerm i k := by
  rw [vertexTerm,vertexTerm,reversed_weight,abs_mirror]

theorem sum_flip (hs : paired U W) (i : ℤ) : vertexTotal U (-i) = vertexTotal W i :=
  reverse_sum hs _ _ (price_flip i)

theorem vertex_flip (v : Vertex) : vertexPay (mirror v) = vertexPay v := by
  rw [vertexPay,vertexPay,kind_mirror,mirror_at]
  cases v.kind with
  | coarse j => simp only [reverseState,rowPrice,reversed_weight]
  | fine l r =>
    apply sum_flip
    intro i;rw [Finset.mem_Icc,Finset.mem_Icc];omega

theorem low_flip (i k : ℤ) (r : ℕ) : lowNat (-i) r (-k) = lowNat i r k := by
  rw [lowNat,lowNat,dUnit,dUnit,reversed_weight,abs_mirror]

theorem high_flip (i j k : ℤ) (r : ℕ) : highNat (-i) (-j) r (-k) = highNat i j r k := by
  rw [highNat,highNat,low_flip,dUnit,dUnit,dist_mirror,abs_mirror,reversed_weight]

theorem end_flip (hs : paired U W) (v : Vertex) :
    endFee (coord (mirror v)) U (massKey (mirror v))=endFee (coord v) W (massKey v) := by
  have he (i : ℤ) : extraCost (-coord v) (-i)=extraCost (coord v) i := by
    rw [extraCost,extraCost,reversed_weight,extraUnit,extraUnit,reserve,reserve,abs_mirror]
  rw [endFee,endFee,mirror_at,mass_mirror,reverse_sum hs _ _ he]

theorem base_flip (hs : paired U W) (n : ℕ) : baseline U n=baseline W n := by
  have hh : zMass U pointMass = zMass W pointMass := reverse_sum hs _ _ reversed_weight
  rw [baseline,baseline,hh]

end Wits.Gaussian.Local.Chain
