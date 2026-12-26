/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndFlowDensity_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {ι : Type} [Fintype ι] {f : ℝ → ℝ}

def numerator (C : ι → Cell) (f : ℝ → ℝ) (y q b t : ℝ) :=
  ∑ j, (((C j).q-q)*slab (C j) (score (C j) f y q b) t +
    traceTerm (C j) (inside (C j) f y q b) t)

def H (C : ι → Cell) (f : ℝ → ℝ) (y q t : ℝ) :=
  numerator C f y q (receiver C f y q t) t / total C f y q t

theorem linear_deriv (C : ι → Cell) (hf : Continuous f) (y q b a : ℝ) :
    HasDerivAt (linear C f y q b)
      (q * total C f y q a + numerator C f y q b a) a := by
  rw [total,numerator,Finset.mul_sum,←Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (u:=Finset.univ) (A:=fun j => slab (C j) (inside (C j) f y q b))
    (fun j _ => relative_deriv (C j) hf y q b a)

theorem quotient_derivative {N P : ℝ → ℝ} {q a b d : ℝ}
    (hd : DifferentiableAt ℝ P a) (hp : P a ≠ 0) (hb : b = N a/P a)
    (hn : HasDerivAt (fun t => N t - b*P t) (q*P a + d) a) :
    HasDerivAt (fun t => N t / P t - t*q) (d/P a) a := by
  have h := hn.fun_add (hd.hasDerivAt.const_mul b)
  simp only [sub_add_cancel] at h
  have he := (h.div hd.hasDerivAt hp).sub ((hasDerivAt_id' a).mul_const q)
  convert he using 1
  rw [hb]
  field_simp
  ring

theorem receiver_relative (C : ι → Cell) (hf : Continuous f) (y q a : ℝ)
    (hp : total C f y q a ≠ 0) :
    HasDerivAt (fun t => receiver C f y q t - t*q) (H C f y q a) a := by
  apply quotient_derivative (N:=linear C f y q 0) (b:=receiver C f y q a)
    (total_diff C hf y q a) hp rfl
  exact (linear_deriv C hf y q (receiver C f y q a) a).congr_of_eventuallyEq
    (.of_forall fun t => (shifted_first C hf y q _ t).symm)

theorem row_relative [Nonempty ι] (C : ι → Cell) (hf : Continuous f)
    (hp : ∀ x, 0 < f x) (y a : ℝ) (hs : ∀ j, left (C j) a < right (C j) a)
    (i : ι) (x : ℝ) :
    HasDerivAt (fun t => val (C i) t x - receiver C f y (C i).q t)
      (-H C f y (C i).q a) a := by
  have hh := receiver_relative C hf y (C i).q a (strictly_positive C hf hp _ _ _ hs).ne'
  exact (hh.const_sub ((C i).u x)).congr_of_eventuallyEq (.of_forall fun t =>
    by unfold val;ring)

end Wits.Gaussian.V13.Flow
