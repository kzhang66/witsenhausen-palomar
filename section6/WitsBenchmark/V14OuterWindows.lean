/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterArc_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

structure Window where
  l₀ : ℝ
  h₀ : ℝ
  l₁ : ℝ
  h₁ : ℝ

def Window.range (w : Window) (t : ℝ) :=
  Icc ((1-t)*w.l₀+t*w.l₁) ((1-t)*w.h₀+t*w.h₁)

def Window.fits (w : Window) (u v : ℝ) : Prop :=
  u ∈ Icc w.l₀ w.h₀ ∧ v ∈ Icc w.l₁ w.h₁

def Window.short (w : Window) (d : ℝ) : Prop :=
  w.h₀-w.l₀ ≤ d ∧ w.h₁-w.l₁ ≤ d

def Window.right (w z : Window) (d : ℝ) : Prop :=
  d ≤ z.l₀-w.h₀ ∧ d ≤ z.l₁-w.h₁

def Window.size (w : Window) := |w.l₀| + |w.h₀| + |w.l₁| + |w.h₁|

variable {w z : Window} {d u v t : ℝ}

theorem Window.size_nonneg (w : Window) : 0 ≤ w.size := by unfold size;positivity

theorem Window.bounded (hs : w.fits u v) : |u| ≤ w.size ∧ |v-u| ≤ w.size := by
  obtain ⟨⟨hu,hu'⟩,⟨hv,hv'⟩⟩ := hs
  unfold size
  rw [abs_le,abs_le]
  constructor <;> constructor <;> linarith [le_abs_self w.h₀,le_abs_self w.h₁,
    neg_le_abs w.l₀,neg_le_abs w.l₁,abs_nonneg w.l₀,abs_nonneg w.l₁,
    abs_nonneg w.h₀,abs_nonneg w.h₁]

theorem Window.between (hs : w.fits u v) (ht : t ∈ Icc (0:ℝ) 1) :
    u+t*(v-u) ∈ w.range t := by
  obtain ⟨⟨hu,hu'⟩,⟨hv,hv'⟩⟩ := hs
  have hl := segment_gap (sub_nonneg.mpr hu) (sub_nonneg.mpr hv) ht
  have hr := segment_gap (sub_nonneg.mpr hu') (sub_nonneg.mpr hv') ht
  constructor <;> linarith only [hl,hr]

theorem Window.radius (hs : w.short d) (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ m, ∀ u ∈ w.range t, |u-m| ≤ d/2 := by
  let a := (1-t)*w.l₀+t*w.l₁
  let b := (1-t)*w.h₀+t*w.h₁
  have he : b-a ≤ d := by
    unfold a b
    linarith only [mul_le_mul_of_nonneg_left hs.1 (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left hs.2 ht.1]
  refine ⟨(a+b)/2,?_⟩
  intro u hu
  change u ∈ Icc a b at hu
  have hh {u a b : ℝ} (ha : a ≤ u) (hb : u ≤ b) (hd : b-a ≤ d) : |u-(a+b)/2| ≤ d/2 := by
    rw [abs_le]
    constructor <;> linarith only [ha,hb,hd]
  exact hh hu.1 hu.2 he

theorem Window.separated (hr : w.right z d ∨ z.right w d) (ht : t ∈ Icc (0:ℝ) 1)
    (hu : u ∈ w.range t) (hv : v ∈ z.range t) : d ≤ |v-u| := by
  rcases hr with hr|hr
  · exact ((segment_gap hr.1 hr.2 ht).trans (sub_le_sub hv.1 hu.2)).trans (le_abs_self _)
  · rw [abs_sub_comm]
    exact ((segment_gap hr.1 hr.2 ht).trans (sub_le_sub hu.1 hv.2)).trans (le_abs_self _)

variable {ι : Type} [Fintype ι] {μ : Measure ℝ} {ν : ι → Measure ℝ}
    {U T : ℝ → ℝ} {D : ι → ι → ℝ} {W : ι → ℝ} {B : ι → Window}

structure Partition (μ : Measure ℝ) (ν : ι → Measure ℝ) (U T : ℝ → ℝ)
    (B : ι → Window) (D : ι → ι → ℝ) (W : ι → ℝ) : Prop where
  split : μ = ∑ i, ν i
  positive : ∀ i, ν i ≠ 0
  initial : Measurable U
  finalSignal : Measurable T
  fits : ∀ i, ∀ᵐ x ∂ν i, (B i).fits (U x) (T x)
  narrow : ∀ i, (B i).short (W i)
  distant : ∀ i j, j ≠ i → 5.39 ≤ D i j ∧
    ((B i).right (B j) (D i j) ∨ (B j).right (B i) (D i j))
  widths : ∀ i, W i = 0.42 ∨ W i = 0.52

theorem Partition.cap (h : Partition μ ν U T B D W) (i : ι) :
    ∀ᵐ x ∂ν i, |U x| ≤ 1+∑ j, (B j).size ∧ |T x-U x| ≤ 1+∑ j, (B j).size := by
  have hs : (B i).size ≤ 1+∑ j, (B j).size :=
    (Finset.single_le_sum (f:=fun j => (B j).size) (fun _ _ => Window.size_nonneg _)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  exact (h.fits i).mono fun _ hx =>
    ⟨(Window.bounded hx).1.trans hs,(Window.bounded hx).2.trans hs⟩

end Wits.Gaussian.V14.Outer
