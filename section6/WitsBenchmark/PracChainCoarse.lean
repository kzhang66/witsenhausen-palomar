/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracChainBlocks_T_M
public import WitsBenchmark.PracDDTotal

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

variable {r : ℕ} {i j : ℤ}

theorem red_signal (hD : 0.16 ≤ R h a) (hj : ⌊100*R h a⌋=(r:ℤ))
    (hi : i=index a t) (j : ℤ) : selected h a (site j) t = red i r j := by
  rw [selected,if_neg (not_lt.mpr hD),roundedD,bin,hj,Int.cast_natCast,red,hi,index_move]

theorem red_start (hr : r ≤ 35) (i : ℤ) : (r:ℝ)/100 ≤ red i r i := by
  have hr' : (r:ℝ)/100 ≤ 0.35 := by
    have h' : (r:ℝ) ≤ 35 := by exact_mod_cast hr
    linarith
  rw [red,sub_self,abs_zero]
  obtain ⟨d,_,h1⟩ := attained ((r:ℝ)/100) 0
  rw [h1,quadratic]
  exact (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hr') (sq_nonneg _))).trans
    (le_add_of_nonneg_right (by positivity))

theorem red_price (hr : r ≤ 35) (i : ℤ) :
    feeMass (Route.pay (pointMass i) (1000000*r)) ≤ cash i*red i r i := by
  apply le_trans (Route.pay_bound _ _)
  apply mul_le_mul_of_nonneg_left _ (cash_pos i)
  apply le_trans _ (red_start hr i)
  push_cast;exact le_of_eq (by ring)

theorem central_site (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ b)
    (hh : ∀ y, |h y| ≤ 2*|y|+b) (hS : CompleteCenters S (R h)) (ha : a ∈ S)
    (ht : t ∈ Ico (0:ℝ) 1) :
    quotes S h (index a t) = selected h a (site (index a t)) := by
  exact matched hc hm hb hh hS ha ((index_dist a ht).trans (by norm_num))
    (index_owned hc hm hb hh ((hS _).mp ha).1 (actual_street hS ha) ht)

theorem coarse_cost (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ b)
    (hh : ∀ y, |h y| ≤ 2*|y|+b) (hS : CompleteCenters S (R h)) (ha : a ∈ S)
    (ht : t ∈ Ico (0:ℝ) 1) (hD : 0.16 ≤ R h a) {k : Fin 19}
    (hk : ⌊100*R h a⌋=(k.val:ℤ)+16) :
    feeMass (rowPrice (index a t) (.coarse k)) ≤ cash (index a t)*quotes S h (index a t) t := by
  have hj : ⌊100*R h a⌋=((16+k.val:ℕ):ℤ) := by omega
  rw [central_site hc hm hb hh hS ha ht,red_signal hD hj rfl,rowPrice]
  exact red_price (by omega) _

end Wits.Gaussian.Local.Chain
