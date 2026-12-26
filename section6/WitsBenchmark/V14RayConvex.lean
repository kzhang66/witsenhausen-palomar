/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14RayStripSum

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
open Parameters Reference Central Outer Signal Packet Source Allocation
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t y : ℝ} {j : Bin} {n r k m : ℕ} {i : Bool}
namespace Jet
open Finset

def mass := (0.99987:ℝ) * (0.01*0.99930)
def jetSum (F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (i : Bool) (m : ℕ) (x : ℝ) :=
  ∑ j ∈ range 600, F (rates i).G (density i (obs j)) (amount (10*m)) (obs j) x
def path (i : Bool) (m k : ℕ) (x : ℝ) :=
  classical.k^2*(x-knot k)^2 + mass * jetSum f i m x
def slope (i : Bool) (m k : ℕ) (x : ℝ) :=
  2*classical.k^2*(x-knot k) + mass * jetSum j1 i m x
def second (i : Bool) (m : ℕ) (x : ℝ) :=
  2*classical.k^2 + mass * jetSum j2 i m x

theorem path_d (i : Bool) (hm : m ≤ 9) (k : ℕ) (x : ℝ) :
    HasDerivAt (path i m k) (slope i m k x) x := by
  have he : HasDerivAt (jetSum f i m) (jetSum j1 i m x) x := by
    unfold jetSum
    exact HasDerivAt.fun_sum (fun j _ => f_d (pos ..) (share_pos hm).le x _ _)
  have hu := (((hasDerivAt_id' x).sub_const (knot k)).fun_pow 2).const_mul (classical.k^2)
  refine HasDerivAt.congr_deriv (hu.fun_add (he.const_mul mass)) (Eq.symm ?_)
  unfold slope
  ring

theorem slope_d (i : Bool) (hm : m ≤ 9) (k : ℕ) (x : ℝ) :
    HasDerivAt (slope i m k) (second i m x) x := by
  have he : HasDerivAt (jetSum j1 i m) (jetSum j2 i m x) x := by
    unfold jetSum
    exact HasDerivAt.fun_sum (fun j _ => j1_d (pos ..) (share_pos hm).le x _ _)
  have hu := ((hasDerivAt_id' x).sub_const (knot k)).const_mul (2*classical.k^2)
  refine HasDerivAt.congr_deriv (hu.fun_add (he.const_mul mass)) (Eq.symm ?_)
  unfold second
  ring

theorem window_size (i : Bool) (hx : 53.7 ≤ x) : 9 ≤ x - (rates i).G := by
  cases i <;> norm_num [rates] <;> linarith only [hx]

theorem second_nonneg (i : Bool) (hm : m ≤ 9) (hx : x ∈ Icc (53.7:ℝ) 55.2) :
    0 ≤ second i m x := by
  unfold second
  refine add_nonneg (by positivity) (mul_nonneg (by norm_num [mass]) ?_)
  refine le_trans (mul_nonneg (show 0 ≤ (x-(rates i).G)^2/9 by positivity)
    (strip_sum i hm hx)) ?_
  rw [mul_sum]
  unfold jetSum
  apply sum_le_sum
  intro j hj
  have he : (j:ℝ) < 600 := by exact_mod_cast mem_range.mp hj
  apply j2_lower (pos ..) (share_pos hm).le (window_size i hx.1)
  unfold obs mesh
  push_cast
  linarith only [hx.1,he]

theorem slope_mono (i : Bool) (hm : m ≤ 9) (k : ℕ) :
    MonotoneOn (slope i m k) (Icc (53.7:ℝ) 55.2) := by
  have he : DifferentiableOn ℝ (slope i m k) (Icc (53.7:ℝ) 55.2) :=
    fun x _ => (slope_d i hm k x).differentiableAt.differentiableWithinAt
  apply monotoneOn_of_deriv_nonneg (convex_Icc ..) he.continuousOn (he.mono interior_subset)
  intro x hx
  rw [(slope_d i hm k x).deriv]
  exact second_nonneg i hm (interior_subset hx)

def delta (i : Bool) (m k : ℕ) (x : ℝ) := path i m k (x+0.001) - path i m k x

theorem delta_mono (i : Bool) (hm : m ≤ 9) (k : ℕ) :
    MonotoneOn (delta i m k) (Icc (53.7:ℝ) 55.19) := by
  have hd (x : ℝ) : HasDerivAt (delta i m k) (slope i m k (x+0.001) - slope i m k x) x := by
    have ht := (path_d i hm k (x+0.001)).comp x ((hasDerivAt_id' x).add_const 0.001)
    rw [mul_one] at ht
    exact ht.sub (path_d i hm k x)
  have he : DifferentiableOn ℝ (delta i m k) (Icc (53.7:ℝ) 55.19) :=
    fun x _ => (hd x).differentiableAt.differentiableWithinAt
  apply monotoneOn_of_deriv_nonneg (convex_Icc ..) he.continuousOn (he.mono interior_subset)
  intro x hx
  rw [(hd x).deriv]
  obtain ⟨hl,hu⟩ := (show x ∈ Icc (53.7:ℝ) 55.19 from interior_subset hx)
  apply sub_nonneg.mpr
  exact slope_mono i hm k ⟨hl,by linarith only [hu]⟩ ⟨by linarith only [hl],by linarith only [hu]⟩
    (by linarith only)
end Jet
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
