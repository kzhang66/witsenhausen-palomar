/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V13EndFlowMoment_M

@[expose] public section

/-! ### V13EndFlowDensity -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {ι : Type} [Fintype ι] {f : ℝ → ℝ}

def total (C : ι → Cell) (f : ℝ → ℝ) (y q t : ℝ) :=
  ∑ j, slab (C j) (density (C j) f y q) t
def linear (C : ι → Cell) (f : ℝ → ℝ) (y q b t : ℝ) :=
  ∑ j, slab (C j) (inside (C j) f y q b) t
def receiver (C : ι → Cell) (f : ℝ → ℝ) (y q t : ℝ) :=
  linear C f y q 0 t / total C f y q t

theorem strictly_positive [Nonempty ι] (C : ι → Cell)
    (hf : Continuous f) (hp : ∀ x, 0 < f x) (y q t : ℝ)
    (hs : ∀ j, left (C j) t < right (C j) t) : 0 < total C f y q t := by
  refine Finset.sum_pos (fun j _ => ?_) Finset.univ_nonempty
  have hh (x : ℝ) : 0 < density (C j) f y q t x :=
    mul_pos (mul_pos norm_pos (Real.exp_pos _)) (hp x)
  exact intervalIntegral.integral_pos (hs j)
    (continuous_slice (density_cont _ hf _ _) t).continuousOn (fun x _ => (hh x).le)
    ⟨_,left_mem_Icc.mpr (hs j).le,hh _⟩

theorem total_diff (C : ι → Cell) (hf : Continuous f) (y q t : ℝ) :
    DifferentiableAt ℝ (total C f y q) t := by
  exact (HasDerivAt.fun_sum (u:=Finset.univ) (A:=fun j => slab (C j) (density (C j) f y q))
    (fun j _ => (density_cell (C j) hf y q t).differentiableAt.hasDerivAt)).differentiableAt

theorem shifted_first (C : ι → Cell) (hf : Continuous f) (y q b t : ℝ) :
    linear C f y q b t = linear C f y q 0 t - b*total C f y q t := by
  rw [linear,linear,total,Finset.mul_sum,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  let c := C j
  have h₁ : Continuous (inside c f y q 0 t) := by
    have := c.hu
    unfold inside density zed val gauss
    fun_prop
  have h₂ : Continuous (fun x => b*density c f y q t x) :=
    continuous_const.mul (continuous_slice (density_cont c hf y q) t)
  rw [slab,slab,slab,←intervalIntegral.integral_const_mul,
      ←intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _)]
  exact intervalIntegral.integral_congr fun x _ => by simp only [inside];ring

end Wits.Gaussian.V13.Flow
end
end

/-! ### V13EndFlowRelative -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11

def score (c : Cell) (f : ℝ → ℝ) (y q b a x : ℝ) :=
  (1 + (val c a x - b)*zed c y q a x)*density c f y q a x

theorem score_cont (c : Cell) {f : ℝ → ℝ} (hf : Continuous f) (y q b a : ℝ) :
    Continuous (score c f y q b a) := by
  have := c.hu
  unfold score density zed val gauss
  fun_prop

theorem relative_deriv (c : Cell) {f : ℝ → ℝ} (hf : Continuous f) (y q b a : ℝ) :
    HasDerivAt (slab c (inside c f y q b))
      (q * slab c (density c f y q) a +
        ((c.q-q)*slab c (score c f y q b) a + traceTerm c (inside c f y q b) a)) a := by
  have hd : Continuous (fun x => q*density c f y q a x) :=
    continuous_const.mul (continuous_slice (density_cont c hf y q) a)
  have hs : Continuous (fun x => (c.q-q)*score c f y q b a x) :=
    continuous_const.mul (score_cont c hf y q b a)
  have he : slab c (changeInside c f y q b) a =
      q*slab c (density c f y q) a + (c.q-q)*slab c (score c f y q b) a := by
    rw [slab,slab,slab,←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul,
      ←intervalIntegral.integral_add (hd.intervalIntegrable _ _) (hs.intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun x _ => by unfold score changeInside;ring
  rw [←add_assoc,←he]
  exact inside_cell c hf y q b a

theorem bulk_local (c : Cell) (f : ℝ → ℝ) (y b a : ℝ) :
    (c.q-c.q) * slab c (score c f y c.q b) a = 0 := by rw [sub_self,zero_mul]

end Wits.Gaussian.V13.Flow
end
end

/-! ### V13EndFlowWork -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {ι : Type} [Fintype ι] {C : ι → Cell} {f : ℝ → ℝ} {R t : ℝ}

def effort (c : Cell) (f : ℝ → ℝ) (K t x : ℝ) := K*(val c t x-x)^2*f x
def push (c : Cell) (f : ℝ → ℝ) (K t x : ℝ) := 2*K*(val c t x-x)*c.q*f x

theorem effort_cont (c : Cell) (hf : Continuous f) (K : ℝ) :
    Continuous (Function.uncurry (effort c f K)) ∧
    Continuous (Function.uncurry (push c f K)) := by
  have := c.hu
  constructor
  · unfold Function.uncurry effort val;fun_prop
  · unfold Function.uncurry push val;fun_prop

theorem cell_push (c : Cell) (hf : Continuous f) (K a : ℝ) :
    HasDerivAt (slab c (effort c f K))
      (slab c (push c f K) a + traceTerm c (effort c f K) a) a := by
  apply slab_deriv c (effort_cont c hf K).1 (effort_cont c hf K).2
  intro t x
  refine HasDerivAt.congr_deriv (((((signal_deriv c t x).sub_const x).pow 2).const_mul K).mul_const (f x)) ?_
  unfold push
  ring

def payment (C : ι → Cell) (f : ℝ → ℝ) (K t : ℝ) := ∑ i, slab (C i) (effort (C i) f K) t
def paymentSlope (C : ι → Cell) (f : ℝ → ℝ) (K t : ℝ) (i : ι) :=
  slab (C i) (push (C i) f K) t + traceTerm (C i) (effort (C i) f K) t
theorem pay_deriv (C : ι → Cell) (hf : Continuous f) (K a : ℝ) :
    HasDerivAt (payment C f K) (∑ i, paymentSlope C f K a i) a :=
  HasDerivAt.fun_sum (u:=Finset.univ) (A:=fun i => slab (C i) (effort (C i) f K))
    (fun i _ => cell_push (C i) hf K a)

end Wits.Gaussian.V13.Flow
end
end
