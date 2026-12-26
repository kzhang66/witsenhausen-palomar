/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeCoreInterior
public import WitsBenchmark.V14BridgeCoreStation
public import WitsBenchmark.V14BridgeCoreWindowSplit

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach
open Reference V13.FixedPath Link Remote
set_option maxHeartbeats 3800000
set_option maxRecDepth 11000
variable {θ x a d : ℝ} {v : Fin 14 → ℝ} {i : Fin 13} {T : ℝ → ℝ}

/-- The two anchors need not be mirror images. -/
structure EndCell (T : ℝ → ℝ) (c a : ℝ) : Prop where
  anchor : a ∈ Icc (44.49:ℝ) 44.66
  band : ∀ x ∈ Ioo c 49.4, T x ∈ Icc a (a+0.50)

def offsets (T : ℝ → ℝ) (θ : ℝ) (v : Fin 14 → ℝ) (a d : ℝ) (i : Fin 13) :=
  if i=0 then -(a+0.25) else if i=12 then d+0.25 else T (midpoint θ v i)


/-- Generic local condition shared by the original unlifted estimate and
    the direct test based on the error after the lift. -/
def InCells (T : ℝ → ℝ) (θ : ℝ) (v : Fin 14 → ℝ) :=
  ∀ i, Inner i → ∀ x ∈ Ioo (lo θ v i) (hi θ v i),
    |T x-T (midpoint θ v i)| ≤ 0.179 ∧ |T x-phaseCenter θ i| < 0.40

theorem permit_from_cells (b : Box θ v) (h : InCells T θ v)
    (hl : EndCell (flipLaw T) (-(hi θ v 0)) a) (hr : EndCell T (lo θ v 12) d) :
    permitted θ v T (offsets T θ v a d) := by
  have he := endpoint_pair θ b.first b.last
  intro i
  have hn : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ hi θ v i := ae_iff.mpr (by simp)
  filter_upwards [ae_restrict_mem (show MeasurableSet (switchSet θ v i) from measurableSet_Ioc),
    ae_restrict_of_ae hn] with x hx hx'
  have hm : x ∈ Ioo (lo θ v i) (hi θ v i) := ⟨hx.1,lt_of_le_of_ne hx.2 hx'⟩
  by_cases hi0 : i = 0
  · subst i
    have h0 : lo θ v 0 = -49.4 := he.1
    have hz := hl.band (-x) ⟨neg_lt_neg hm.2,by linarith only [hm.1,h0]⟩
    simp only [flipLaw,neg_neg] at hz
    simp only [offsets,if_pos,allowed]
    refine ⟨abs_le.mpr ⟨?_,?_⟩,fun h0' => False.elim (h0' rfl),fun _ => ?_⟩ <;>
      linarith only [hz.1,hz.2,hl.anchor.1,b.edge_centers.1]
  by_cases hiN : i = 12
  · subst i
    have hN : hi θ v 12 = 49.4 := he.2
    have hz := hr.band x ⟨hm.1,hN ▸ hm.2⟩
    simp only [offsets,if_neg hi0,if_pos,allowed]
    refine ⟨abs_le.mpr ⟨?_,?_⟩,fun _ => ?_,fun hn' => False.elim (hn' rfl)⟩ <;>
      linarith only [hz.1,hz.2,hr.anchor.1,b.edge_centers.2]
  obtain ⟨he',hc⟩ := h i ⟨hi0,hiN⟩ x hm
  rw [offsets,if_neg hi0,if_neg hiN]
  refine ⟨he'.trans (by norm_num),fun _ => ?_,fun _ => ?_⟩ <;>
    linarith only [(abs_lt.mp hc).1,(abs_lt.mp hc).2]

theorem localize (ht : T ∈ classical.canonical) (b : Box θ v) (h : Internal T θ v)
    (hl : EndCell (flipLaw T) (-(hi θ v 0)) a) (hr : EndCell T (lo θ v 12) d) :
    permitted θ v T (offsets T θ v a d) := by
  refine permit_from_cells b ?_ hl hr
  intro j hj y hy
  obtain ⟨he,hc⟩ := branch_limit ht b h hj hy
  exact ⟨he,hc.trans (by norm_num)⟩

end Wits.Gaussian.V14.Inward.Reach
