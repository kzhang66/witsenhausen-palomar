/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterGapTraces
public import WitsBenchmark.V14OuterGapLiftFlow
public import WitsBenchmark.V14OuterTraces12
public import WitsBenchmark.V14OuterRetained13
public import Mathlib.MeasureTheory.Order.Group.Lattice

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Rows

def leftward (T : ℝ → ℝ) (x : ℝ) := -T (-x)

structure Ray (p : Parameters) (T : ℝ → ℝ) (a s b A : ℝ) where
  f : ℝ → ℝ
  g : ℝ → ℝ
  r : ℝ
  z : ℝ
  first : a < s
  next : s < r
  length : s-a ≤ 8.35
  before : z ∈ Icc s r
  cutoff : z ≤ b
  inward : Branch f a s
  outward : Branch g s r
  gap : retainedLower s ≤ intervalMean p g s r - intervalMean p f a s
  offset : intervalMean p g s r-s ≤ 4.15
  near : ∀ y ∈ Ioo a s, |T y-A| ≤ 0.57
  width : g z-g s ≤ 0.42
  keep : EqOn T f (Ioo a s)
  fill : ∀ x ∈ Ioo s b, T x = g (min x z)

variable {p : Parameters} {a b A s x y w m l h : ℝ} {T : ℝ → ℝ}

theorem cell_ae (p : Parameters) (a b : ℝ) : ∀ᵐ x ∂cellLaw p a b, x ∈ Ioo a b := by
  have h₀ : ∀ᵐ x ∂p.source, x ≠ b := by simp [ae_iff]
  filter_upwards [ae_restrict_mem measurableSet_Ioc,h₀.filter_mono ae_restrict_le] with x hx hx'
  exact ⟨hx.1,lt_of_le_of_ne hx.2 hx'⟩

def InBand (T : ℝ → ℝ) (a b l h : ℝ) := ∀ x ∈ Ioo a b, T x ∈ Icc l h
theorem InBand.right (hr : InBand T a b l h) (p : Parameters) :
    ∀ᵐ x ∂cellLaw p a b, T x ∈ Icc l h :=
  (cell_ae _ _ _).mono hr

theorem InBand.left (hr : InBand (leftward T) (-b) (-a) l h) (p : Parameters) :
    ∀ᵐ x ∂cellLaw p a b, T x ∈ Icc (-h) (-l) := by
  filter_upwards [cell_ae p a b] with x hx
  have hh := hr (-x) ⟨neg_lt_neg hx.2,neg_lt_neg hx.1⟩
  simp only [leftward,neg_neg] at hh
  constructor <;> linarith only [hh.1,hh.2]

namespace Ray
variable (q : Ray p T a s b A)

theorem incident (hl : w ≤ retainedLower s) : Incident p s (q.f s) (q.g s) w :=
  branch_incident q.first q.next q.length q.inward q.outward (hl.trans q.gap) q.offset

theorem last_value (hx : x ∈ Ioo s b) : T x ∈ Icc (q.g s) (q.g q.z) := by
  rw [q.fill x hx]
  exact ⟨sub_nonneg.mp (q.outward.difference le_rfl ((min_le_right x q.z).trans q.before.2)
    (le_min hx.1.le q.before.1)).1,sub_nonneg.mp (q.outward.difference (le_min hx.1.le q.before.1)
      q.before.2 (min_le_right _ _)).1⟩

theorem penultimate : InBand T s b (q.g s) (q.g q.z) := fun _ => q.last_value

theorem previous : InBand T a s (q.f a) (q.f s) := by
  intro x hx
  rw [q.keep hx]
  exact ⟨sub_nonneg.mp (q.inward.difference le_rfl hx.2.le hx.1.le).1,
    sub_nonneg.mp (q.inward.difference hx.1.le le_rfl hx.2.le).1⟩

theorem narrow : q.f s-q.f a ≤ 0.42 := by
  linarith only [q.length,(q.inward.difference le_rfl le_rfl q.first.le).2]

theorem close : A-0.57 ≤ q.f a ∧ q.f s ≤ A+0.57 := by
  have hn (x : ℝ) (hx : x ∈ Icc a s) : |q.f x-A| ≤ 0.57 := by
    have hcl : x ∈ closure (Ioo a s) := by rwa [closure_Ioo q.first.ne]
    haveI : NeBot (𝓝[Ioo a s] x) := mem_closure_iff_nhdsWithin_neBot.mp hcl
    apply le_of_tendsto (((q.inward.continuous x hx).mono Ioo_subset_Icc_self).tendsto.sub_const A).abs
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [←q.keep hy]
    exact q.near _ hy
  constructor
  · linarith only [(abs_le.mp (hn a ⟨le_rfl,q.first.le⟩)).1]
  · linarith only [(abs_le.mp (hn s ⟨q.first.le,le_rfl⟩)).2]

end Ray
end Rows

end Wits.Gaussian.V14.Outer
