/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracChainShort
public import WitsBenchmark.PracLongMoney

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

def regular (U : Finset ℤ) := budget U cash (fun _ => 0.35)
def fringe (U : Finset ℤ) (v : Vertex) := U.filter fun k => |k-coord v| ≤ 99

def tailCost (U : Finset ℤ) (v : Vertex) : ℝ :=
  match v.kind with
  | .coarse j => ∑ k ∈ U, if |k-coord v| ≤ 99 then feeMass (lowNat (coord v) (16+j.val) k)
                            else cash k*0.35
  | .fine _ _ => regular U + feeMass (endFee (coord v) (fringe U v) (massKey v))

def outlet (U : Finset ℤ) (S : Finset ℝ) (h : ℝ → ℝ) (t a : ℝ) (v : Vertex) :=
  (∀ l r, v.kind = .fine l r → ∀ k ∈ U, restraint h a (site k) ≤ quotes S h k t) ∧
  (∀ j, v.kind = .coarse j → ∀ k ∈ U,
    quotes S h k t = red (coord v) (16+j.val) k ∨ 0.35 ≤ quotes S h k t)

theorem half_nonneg (h : ℝ → ℝ) (a : ℝ) : 0 ≤ leftPart h a ∧ 0 ≤ rightPart h a := by
  constructor <;> exact integral_nonneg (fun _ => mul_nonneg (ladder_pos _).1.le (sq_nonneg _))

theorem regular_le {U : Finset ℤ} (hp : ∀ k ∈ U, 0.35 ≤ quotes S h k t) :
    regular U ≤ siteBill S h t U := budget_le (fun k _ => cash_pos k) hp

theorem larger_set {U W : Finset ℤ} (hw : W ⊆ U) (hp : ∀ k ∈ U, 0.35 ≤ quotes S h k t)
    (hh : regular W+x ≤ siteBill S h t W+y) : regular U+x ≤ siteBill S h t U+y := by
  have hv := regular_le (S:=S) (h:=h) (t:=t) (U:=U \ W)
    (fun k hk => hp k (Finset.mem_sdiff.mp hk).1)
  unfold regular siteBill budget at *
  have hu := Finset.sum_sdiff hw (f:=fun k => cash k*quotes S h k t)
  have hz := Finset.sum_sdiff hw (f:=fun k => cash k*(0.35:ℝ))
  linarith only [hh,hv,hu,hz]

theorem coarse_tail {U : Finset ℤ} (hp : outlet U S h t a v)
    {j : Fin 19} (he : v.kind = .coarse j) :
    tailCost U v ≤ siteBill S h t U := by
  simp only [tailCost,he,siteBill,budget]
  apply Finset.sum_le_sum
  intro k hk
  split
  · refine le_trans (low_red (show 16+j.val ≤ 35 by omega) _ _) (mul_le_mul_of_nonneg_left ?_ (cash_pos k))
    rcases hp.2 j he k hk with heq|hu
    · rw [heq];exact min_le_left _ _
    exact (min_le_right _ _).trans hu
  next ht =>
    apply mul_le_mul_of_nonneg_left _ (cash_pos k)
    rcases hp.2 j he k hk with heq|hu
    · rw [heq,red]
      apply le_of_lt (d_far (by have hj : (16:ℝ) ≤ ((16+j.val:ℕ):ℝ) := by push_cast;linarith
                                linarith only [hj]) ?_)
      rw [site,site,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 0.04)]
      have h1 : (100:ℝ) ≤ |(k:ℝ)-(coord v:ℝ)| := by exact_mod_cast (show 100 ≤ |k-coord v| by omega)
      linarith
    exact hu

end Wits.Gaussian.Local.Chain
