/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoBlocks

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central


variable {A Q L θ : ℝ}

def Active (T : ℝ → ℝ) (a q : ℝ) :=
  ∀ x ∈ Ioo a (a+q), T x-a ∈ Icc 0 (0.20*(x-a))

def joint (Q : ℝ) (i : ℕ) := min (i/4:ℝ) Q

theorem joint_le (hQ : Q ∈ Icc (0:ℝ) 5.75) (i : ℕ) :
    joint Q i ∈ Icc 0 Q ∧ joint Q i ≤ joint Q (i+1) := by
  unfold joint
  exact ⟨⟨le_min (by positivity) hQ.1,min_le_right _ _⟩,min_le_min_right Q (by push_cast;linarith)⟩

def slab (p : Parameters) (A Q y : ℝ) (i : ℕ) :=
  weight p A Q (joint Q i) (joint Q (i+1))*bell (y-0.20 * (joint Q (i+1)))

def envelope (p : Parameters) (A Q L y : ℝ) :=
  ((1.001*tail p (A-L)-tail p A)*bell y +
    ∑ i ∈ Finset.range 23, (tail p (A+joint Q i)-tail p (A+joint Q (i+1)))*
      bell (y-0.20 * (joint Q (i+1))))/tail p (A+Q)

theorem slab_control (ht : Measurable T) (hp : p.σ=5) (ha : a ≤ A) (hq : q ≤ Q)
    (hQ : Q ∈ Icc (0:ℝ) 5.75) (hw : Active T a q) (hy : y ≤ z) (hc : 1.5 ≤ y) :
    (accum p T (a+q) (a+z) (a+Q)-accum p T (a+q) (a+z) a)/tail p (a+q) ≤
      ∑ i ∈ Finset.range 23, slab p A Q y i := by
  let F := fun i => accum p T (a+q) (a+z) (a+joint Q i)/tail p (a+q)
  have h' : F 23-F 0 ≤ ∑ i ∈ Finset.range 23, slab p A Q y i := by
    rw [← Finset.sum_range_sub F 23]
    apply Finset.sum_le_sum
    intro i _
    have hd := (joint_le hQ i).1
    have he := (joint_le hQ (i+1)).1
    have hh : joint Q (i+1) ∈ Icc (0:ℝ) 5.75 := ⟨he.1,he.2.trans hQ.2⟩
    unfold F slab
    rw [← sub_div]
    apply step_upper ht hp ha hq (joint_le hQ i).2 he.2 _ hy
      (by linarith only [hc,hh.2])
    intro x hx hr
    have hv := hw x ⟨by linarith [hx.1,hd.1],hr⟩
    linarith only [hv.2,hx.2]
  have h0 : joint Q 0 = 0 := by simp [joint,hQ.1]
  have h1 : joint Q 23 = Q := by unfold joint;exact min_eq_right (by norm_num; linarith [hQ.2])
  unfold F at h'
  rwa [h1,h0,add_zero,← sub_div] at h'


theorem envelope_sum (p : Parameters) (A Q L y : ℝ) :
    envelope p A Q L y =
      0.001 * (tail p (A-L) / tail p (A+Q)) * bell y + weight p A Q (-L) 0*bell y +
      ∑ i ∈ Finset.range 23, slab p A Q y i := by
  unfold envelope slab weight
  rw [add_div,Finset.sum_div,add_zero,show A+(-L)=A-L by ring]
  congr 1
  · ring
  apply Finset.sum_congr rfl
  intro i _
  ring


end Wits.Gaussian.V14.Geo.OuterTrial
