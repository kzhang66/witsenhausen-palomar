/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracPacketBound
public import WitsBenchmark.PracTraceLength

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Scatter.Narrow
set_option maxHeartbeats 5800000
set_option maxRecDepth 6200
open Low
open Parameters Trace TableBound
open Real (exp)
variable {w b t v d z x y a m n D e r k l g B W A X Y : ℝ}
variable {s : Side} {p : Parameters} {T F : ℝ → ℝ} 
variable {i j : ℕ} {q u h : ℤ}

variable {S : Set ℝ} {μ ν σ τ : Measure ℝ}
def Radius (S : Set ℝ) (a w : ℝ) := ∀ v ∈ S, |v-a| ≤ w

def Protected (σ : Measure ℝ) (e a m A : ℝ) :=
  m ≤ 30*A ∧ ∀ᵐ v ∂σ, 5.99 ≤ e*(v-a)
def Exposed (σ : Measure ℝ) (S : Set ℝ) (e a m A : ℝ) :=
  m ≤ 0.405*A ∧ ∀ᵐ v ∂σ, 4.6 ≤ e*(v-a) ∧ ∀ u ∈ S, 4.2 ≤ e*(v-u)
def Pattern (μ : Measure ℝ) (S : Set ℝ) (a : ℝ) : Prop :=
  ∃ (ν σ τ : Measure ℝ) (_ : IsProbabilityMeasure ν) (_ : IsProbabilityMeasure σ)
    (_ : IsProbabilityMeasure τ) (A m n : ℝ), Mix μ ν σ τ A m n ∧ (∀ᵐ v ∂ν, v ∈ S) ∧
    ((Exposed σ S 1 a m A ∧ Protected τ (-1) a n A) ∨
    (Protected σ 1 a m A ∧ Exposed τ S (-1) a n A) ∨
    (Protected σ 1 a m A ∧ Protected τ (-1) a n A))

def Estimate (w t k : ℝ) :=
  0 < w ∧ w ≤ 0.52 ∧ ∃ o i : Side,
    o.dist=max 4.2 (4.6-t) ∧ o.ratio=0.405 ∧ o.back=w+t ∧
    i.dist=5.99-t ∧ i.ratio=30 ∧ i.back=w+t ∧
    k ≤ 1-2*w^2-(budget o w+budget i w) ∧ k ≤ 1-2*w^2-(budget i w+budget i w)

theorem shift_mass (h : Mix μ ν σ τ A m n) (x : ℝ) :
    Mix (rebase μ x) (rebase ν x) (rebase σ x) (rebase τ x) A m n := by
  have hm : Measurable (fun v : ℝ => v-x) := measurable_id.sub measurable_const
  refine ⟨h.mass,h.pos,h.neg,?_⟩
  unfold rebase
  rw [h.eq,Measure.map_add _ _ hm,Measure.map_add _ _ hm,
    Measure.map_smul,Measure.map_smul,Measure.map_smul]
  all_goals exact Measurable.aemeasurable (by fun_prop)

theorem shift_band (h : ∀ᵐ v ∂ν, v ∈ S) (hw : 0 < w) (hc : w ≤ 0.52)
    (ha : Radius S a w) (hx : x ∈ S) : Band (rebase ν x) w (w+(x-a)) := by
  obtain ⟨h1,h2⟩ := abs_le.mp (ha x hx)
  refine ⟨hw,hc,by linarith only [h1],by linarith only [h2],?_⟩
  have hm : Measurable (fun v : ℝ => v-x) := measurable_id.sub measurable_const
  apply (ae_map_iff hm.aemeasurable (measurableSet_Icc (a:=-(w+(x-a))) (b:=2*w-(w+(x-a))))).mpr
  filter_upwards [h] with v hv
  exact ⟨by linarith only [(abs_le.mp (ha v hv)).1],by linarith only [(abs_le.mp (ha v hv)).2]⟩

theorem shift_far (h : ∀ᵐ v ∂σ, s.dist ≤ e*(v-x)) : Far (rebase σ x) e s := by
  have hm : Measurable (fun v : ℝ => v-x) := measurable_id.sub measurable_const
  exact (ae_map_iff hm.aemeasurable (measurableSet_le measurable_const (measurable_const.mul measurable_id))).mpr h

theorem protected_side (h : Protected σ e a m A) (hu : e*(x-a) ≤ t)
    (hd : s.dist=5.99-t) (hr : s.ratio=30) :
    Far (rebase σ x) e s ∧ m ≤ s.ratio*A := by
  refine ⟨shift_far ?_,by rw [hr];exact h.1⟩
  filter_upwards [h.2] with v hv
  linarith only [hu,hd,hv]

theorem exposed_side (h : Exposed σ S e a m A) (hx : x ∈ S) (hu : e*(x-a) ≤ t)
    (hd : s.dist=max 4.2 (4.6-t)) (hr : s.ratio=0.405) :
    Far (rebase σ x) e s ∧ m ≤ s.ratio*A := by
  refine ⟨shift_far ?_,by rw [hr];exact h.1⟩
  filter_upwards [h.2] with v hv
  rw [hd];exact max_le (hv.2 x hx) (by linarith only [hu,hv.1])

end Wits.Gaussian.Local.Scatter.Narrow
