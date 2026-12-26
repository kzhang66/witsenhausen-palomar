/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracPocketSequence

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


def shell (F : ℝ → ℝ) (a l r : ℝ) : Set ℝ := inverseBranch F a '' Icc l r

structure Portion (F : ℝ → ℝ) (a l r : ℝ) : Prop where
  center : Center F a
  risk : F a < 0.16
  contains : a ∈ Ioo l r
  reach : ∀ x ∈ Icc l r, |x-a| ≤ 4.15
  inBasin : ∀ x ∈ Icc l r, ∃ u, Opt 0.04 F x u ∧ u ∈ basin F a

theorem data (ht : T ∈ p.canonical) (h : Portion (R (p.fit T)) a l r)
    (hx : x ∈ Icc l r) : BranchData (R (p.fit T)) a x := by
  obtain ⟨u,ho,hu⟩ := h.inBasin x hx
  exact on_both_sides ht h.center h.risk ho hu (h.reach x hx)

theorem physical_frame (ht : T ∈ p.canonical) (h : Portion (R (p.fit T)) a l r)
    (hp : Pattern (p.source.map T) (shell (R (p.fit T)) a l r) a) :
    Frame (p.source.map T) (shell (R (p.fit T)) a l r) a := by
  let f := R (p.fit T)
  let F := inverseBranch f a
  have hf := actual ht
  have he : a ∈ Icc l r := Ioo_subset_Icc_self h.contains
  have hall (x : ℝ) (hx : x ∈ Icc l r) : BranchData f a x := data ht h hx
  have hc : ContinuousOn F (Icc l r) :=
    fun x hx => (hall x hx).2.2.2.2.1.continuousAt.continuousWithinAt
  refine ⟨hp,isPreconnected_Icc.image _ hc,?_,hf,h.center.2,?_⟩
  · refine ⟨a,he,?_⟩
    have hh := hall a he
    have h1 := hf.minimal h.center hh.2.1
    have h2 := hh.1 a
    unfold row at h2
    by_contra hn
    unfold f at h2
    linarith only [h1,h2,sq_pos_of_ne_zero (sub_ne_zero.mpr hn)]
  rintro _ ⟨x,hx,rfl⟩
  have hh := hall x hx
  exact ⟨hh.2.2.1.le,hh.2.2.2.1.le,x,h.reach x hx,hh.1⟩

theorem full_cap (ht : T ∈ p.canonical) (h : Portion (R (p.fit T)) a l r)
    (hp : Pattern (p.source.map T) (shell (R (p.fit T)) a l r) a) :
    ∀ x ∈ Icc l r, CapData (R (p.fit T)) a x := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have hf := physical_frame ht h hp
  intro x hx
  have he := refined hf (mem_image_of_mem (inverseBranch (R (p.fit T)) a) hx)
  refine ⟨data ht h hx,lt_of_le_of_lt he.1 (by norm_num),lt_of_lt_of_le (by norm_num) he.2⟩

theorem packet_strength (ht : T ∈ p.canonical) (h : Portion (R (p.fit T)) a l r)
    (hp : Pattern (p.source.map T) (shell (R (p.fit T)) a l r) a) (hx : x ∈ Icc l r) :
    let f := R (p.fit T)
    let F := inverseBranch f a
    |F x-a| < 0.175 ∧ 0.9294 < deriv (deriv f) (F x)/2 ∧
      0 < deriv F x ∧ deriv F x < 0.042 := by
  have hh := full_cap ht h hp
  have ha : a ∈ Icc l r := Ioo_subset_Icc_self h.contains
  exact ⟨(hh x hx).2.1,(hh x hx).2.2,(packet_bill ht h.center ha hx hh).1 x hx⟩

end Wits.Gaussian.Local.Scatter.Narrow
