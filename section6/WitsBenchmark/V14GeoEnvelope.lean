/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoWindows
public import WitsBenchmark.V14GeoBlocks

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
variable {A Q : ℝ}
def knot (Q : ℝ) (i : ℕ) := min (i/10:ℝ) Q

theorem knot_le (hQ : Q ∈ Icc (0:ℝ) 4.2) (i : ℕ) :
    knot Q i ∈ Icc 0 Q ∧ knot Q i ≤ knot Q (i+1) := by
  unfold knot
  exact ⟨⟨le_min (by positivity) hQ.1,min_le_right ..⟩,min_le_min_right _ (by push_cast;linarith)⟩

def slab (p : Parameters) (A Q y : ℝ) (i : ℕ) :=
  weight p A Q (knot Q i) (knot Q (i+1))*bell (y-gamma (knot Q (i+1)))

def envelope (p : Parameters) (A Q y : ℝ) :=
  (150*bell (y+5.59) + (tail p (A-4.1)-tail p A)*bell y +
    ∑ i ∈ Finset.range 42, (tail p (A+knot Q i)-tail p (A+knot Q (i+1)))*
      bell (y-gamma (knot Q (i+1))))/tail p (A+Q)

theorem slab_control (ht : Measurable T) (hp : p.σ=5) (ha : a ≤ A) (hq : q ≤ Q)
    (hQ : Q ∈ Icc (0:ℝ) 4.2) (hw : Windows T a q) (hy : y ≤ z) (hc : 1.5 ≤ y) :
    (accum p T (a+q) (a+z) (a+Q)-accum p T (a+q) (a+z) a)/tail p (a+q) ≤
      ∑ i ∈ Finset.range 42, slab p A Q y i := by
  let F := fun i => accum p T (a+q) (a+z) (a+knot Q i)/tail p (a+q)
  have h' : F 42-F 0 ≤ ∑ i ∈ Finset.range 42, slab p A Q y i := by
    rw [← Finset.sum_range_sub F 42]
    apply Finset.sum_le_sum
    intro i _
    have hd := (knot_le hQ i).1
    have he := (knot_le hQ (i+1)).1
    have hh : knot Q (i+1) ∈ Icc (0:ℝ) 4.2 := ⟨he.1,he.2.trans hQ.2⟩
    unfold F slab
    rw [← sub_div]
    apply step_upper ht hp ha hq (knot_le hQ i).2 he.2 _ hy
      (by linarith only [hc,(gamma_spec hh).1.2])
    intro x hx hr
    have hv := hw.active x ⟨by linarith [hx.1,hd.1],hr⟩
    exact hv.2.trans (gamma_order.monotoneOn
      ⟨by linarith [hx.1,hd.1],by linarith [hx.2,hh.2]⟩ hh (by linarith [hx.2]))
  have h0 : knot Q 0 = 0 := by simp [knot,hQ.1]
  have h1 : knot Q 42 = Q := by unfold knot;exact min_eq_right (by norm_num; linarith [hQ.2])
  unfold F at h'
  rwa [h1,h0,add_zero,← sub_div] at h'

theorem envelope_sum (p : Parameters) (A Q y : ℝ) :
    envelope p A Q y = 150*bell (y+5.59)/tail p (A+Q) + weight p A Q (-4.1) 0*bell y +
      ∑ i ∈ Finset.range 42, slab p A Q y i := by
  unfold envelope slab weight
  rw [add_div,add_div,Finset.sum_div,add_zero,show A+(-4.1)=A-4.1 by ring]
  congr 1
  · ring
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem prefix_bound (ht : Measurable T) (hp : p.σ=5) (ha : a ≤ A) (hq : q ≤ Q)
    (hQ : Q ∈ Icc (0:ℝ) 4.2) (hw : Windows T a q) (hy : y ≤ z) (hc : 1.5 ≤ y) :
    Packet.P p.source (Iic (a+q)) T (a+z) ≤ envelope p A Q y := by
  have h0 := remote_prefix ht p a q hw.remote hy hc
  have h1 := step_upper ht hp ha hq (by norm_num : (-4.1:ℝ) ≤ 0) hQ.1
    (c:=0) (fun x hx _ => hw.prior x (by linarith [hx.2])) hy (by linarith)
  rw [add_zero,sub_zero] at h1
  have h2 := slab_control ht hp ha hq hQ hw hy hc
  have hφ : 0 ≤ bell (y+5.59) := (phi_pos 0 _).le
  have h3 : tail p (A+Q) ≤ tail p (a+q) :=
    measureReal_mono (Ioi_subset_Ioi (by linarith))
  have h4 := (div_le_div_of_nonneg_right h0 (tpos p (a+q)).le).trans
    (div_le_div_of_nonneg_left (by positivity) (tpos p _) h3)
  rw [prefix_integral ht,envelope_sum,← piece_whole T p (by linarith : a+q ≤ a+Q)]
  unfold accum at h1 h2 h4
  rw [sub_div] at h1 h2
  linarith only [h1,h2,h4]

end Wits.Gaussian.V14.Geo
