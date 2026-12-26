/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracGapResidual

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Table
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Charge Numbers
variable {u c s : ℝ} {p : Parameters}

open Sites
variable {i j l r L U : ℤ} {S T : Finset ℤ} {P Q : ℝ → Prop}

def edgeTotal (i j L l r U : ℤ) :=
  costH i j l r + Route.charge (tableList (j-i).toNat)
    (stateWeight i L l) (stateWeight j r U)

theorem paid_index (E : Facing) (t : ℝ)
    (hi : i=index E.z t) (hj : j=index (E.z+E.g) t) (hij : j-i < 200) :
    E.index t=(j-i).toNat ∧ E.index t < 200 := by
  have he := index_nat E t
  rw [← hi,← hj] at he
  omega

theorem formula_actual (hl : 4.6 ≤ g) (hu : g < 8)
    (hi : i=index a t) (hj : j=index (a+g) t) (hij : j-i < 200)
    (hs : Assigned S P) (ht : Assigned T Q) (hc : Counts P i L l) (hd : Counts Q j r U) :
    feeMass (edgeTotal i j L l r U) =
      feeMass (costH i j l r)+(bySites S T a g hl hu).fee t := by
  let E := bySites S T a g hl hu
  obtain ⟨hx,hy⟩ := paid_index E t hi hj hij
  rw [edgeTotal,add_mass,Facing.fee,if_pos hy,hx]
  change _ = _ + due (j-i).toNat (integerWeight S pointMass a t)
    (integerWeight T pointMass (a+g) t)
  subst i;subst j
  rw [weight_by_state hs hc,weight_by_state ht hd];rfl

def FitsShort (i j l r : ℤ) := 88 ≤ j-i ∧ l+r ≤ j-i-1 ∧
  (if l+r=j-i-1 then |l-r| ≤ 31 else 65 ≤ min l r)

theorem short_ledger (hl : 4.6 ≤ g) (hu : g < 8)
    (e : GEdge h a (a+g) i j l r) (hi : i=index a t) (hj : j=index (a+g) t)
    (hij : j-i < 200) (hs : Assigned S P) (ht : Assigned T Q)
    (hc : Counts P i L l) (hd : Counts Q j r U) :
    FitsShort i j l r ∧
    feeMass (edgeTotal i j L l r U) ≤
      budget (middle i j l r) cash (fun k => betweenCost h a (a+g) (site k)) +
      (sumWeight S pointMass a*rightPart h a+sumWeight T pointMass (a+g)*leftPart h (a+g)) +
      actual h (bySites S T a g hl hu) t := by
  refine ⟨no_false_drop e hij,?_⟩
  rw [formula_actual hl hu hi hj hij hs ht hc hd,actual,add_assoc]
  let E := bySites S T a g hl hu
  change _ ≤ _ + (E.physical h+(E.fee t-E.physical h))
  rw [add_sub_cancel]
  exact add_le_add (short_total e hij) le_rfl

end Wits.Gaussian.Local.Table
