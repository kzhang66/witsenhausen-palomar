/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeStripTraces

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint
open Remote Reference V13.FixedPath Outer Outer.Debit Outer.Rows.Thirteen
open Link Parameters
set_option maxRecDepth 21000
set_option maxHeartbeats 8800000
variable {T h : ℝ → ℝ} {θ x y : ℝ} {v : Fin 14 → ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}
variable {a b : ℝ}

def highRisk (T : ℝ → ℝ) := {z | 0.92 ≤ deriv (deriv (R (classical.fit T))) z / 2}

theorem closed_risk (ht : T ∈ classical.canonical) : IsClosed (highRisk T) := by
  have h : Continuous (deriv (deriv (R (classical.fit T)))) :=
    continuous_iff_continuousAt.mpr fun z => (analytic_row ht z).deriv.deriv.continuousAt
  exact isClosed_le continuous_const (h.div_const 2)

theorem attained_interior (ht : T ∈ classical.canonical) (hc : ContinuousOn T (Ioo a b))
    (hy : y ∈ Ioo (T a) (upperTrace T b)) : y ∈ T '' Ioo a b := by
  have hm := ordered_policy ht
  obtain ⟨_,⟨s,hs,rfl⟩,h₁⟩ := exists_lt_of_lt_csSup
    (show (T '' Iio b).Nonempty from nonempty_Iio.image _) hy.2
  have has : a < s := lt_of_not_ge (fun h => not_le_of_gt (hy.1.trans h₁) (hm h))
  obtain ⟨u,hu,hU⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((ht.2.2 a).eventually (gt_mem_nhds hy.1))
  obtain ⟨r,hra,hr⟩ := exists_between (lt_min hu has)
  have hr₀ : T r < y := hU (show r ∈ Ioo a u from ⟨hra,(lt_min_iff.mp hr).1⟩)
  have hh : Icc r s ⊆ Ioo a b := fun z hz => ⟨hra.trans_le hz.1,hz.2.trans_lt hs⟩
  exact Set.image_mono hh (intermediate_value_Icc (lt_min_iff.mp hr).2.le
    (hc.mono hh) (show y ∈ Icc (T r) (T s) from ⟨hr₀.le,h₁.le⟩))

/-- On a nonempty cell this gives precisely the extra condition needed
    when curvature is known only on the realized branch. -/
theorem bending_iff (ht : T ∈ classical.canonical) (hab : a < b) :
    bending T (T a) (upperTrace T b) ↔
    ContinuousOn T (Ioo a b) ∧
      (∀ᵐ y ∂Outer.Rows.cellLaw classical a b, T y ∈ highRisk T) := by
  constructor
  · intro h
    have hm := trace_mass (a:=a) (b:=b) ht
    exact ⟨fun x hx => (regular_cell ht hm h x hx).1.continuousAt.continuousWithinAt,
      hm.mono (fun _ hz => h _ hz)⟩
  rintro ⟨hc,ha⟩
  have hx : T '' Ioo a b ⊆ highRisk T := by
    rw [Outer.Rows.cellLaw,ae_restrict_iff' measurableSet_Ioc] at ha
    rintro _ ⟨z,hz,rfl⟩
    by_contra hn
    obtain ⟨u,hu,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      ((ht.2.2 z).eventually ((closed_risk ht).isOpen_compl.mem_nhds hn))
    have h₀ : classical.source (Ioo z (min b u)) = 0 := by
      apply measure_mono_null _ (ae_iff.mp ha)
      intro w hw
      obtain ⟨hw₁,hw₂⟩ := lt_min_iff.mp hw.2
      exact fun hf => hs (show w ∈ Ioo z u from ⟨hw.1,hw₂⟩) (hf ⟨hz.1.trans hw.1,hw₁.le⟩)
    have h₁ := gaussianReal_absolutelyContinuous' 0 classical.Vpos h₀
    rw [Real.volume_Ioo,ENNReal.ofReal_eq_zero] at h₁
    exact not_le_of_gt (sub_pos.mpr (lt_min hz.2 hu)) h₁
  have him : Ioo (T a) (upperTrace T b) ⊆ highRisk T :=
    fun _ hy => hx (attained_interior ht hc hy)
  obtain ⟨z,hz⟩ := Set.nonempty_Ioo.mpr hab
  have h₁ := trace_range ht hz
  have h₂ : T a < T z := lt_of_le_of_ne h₁.1 (fun he =>
    hz.1.ne ((state_identity ht a).symm.trans ((congrArg (state T) he).trans (state_identity ht z))))
  have h₃ := closure_minimal him (closed_risk ht)
  rw [closure_Ioo (h₂.trans_le h₁.2).ne] at h₃
  exact fun _ hy => h₃ hy
end Wits.Gaussian.V14.Inward.Reach.Joint
