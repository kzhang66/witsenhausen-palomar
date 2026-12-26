/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingOuterTiltSignal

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


open Saving.Near
variable {L β : ℝ}

theorem integrated_tangent (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hl : L ≤ a-r) (hw : WeightBand a L β) (hy : 1 ≤ y) :
    p.source.real (Ioc (a-L) a)*bell (y+β) ≤
      ∫ x in Ioc (a-L) a, piece T (a+q) (a+y) x ∂p.source := by
  let E := Ioc (a-L) a
  let P := fun x => a-x-β/boundSlope a
  let c := deriv bell (y+β)*boundSlope a
  have hs := (band_data hw).2.2.1
  have hf := frame_from ht hi ho
  have hi' : Integrable (fun x : ℝ => x) p.source :=
    (memLp_two_iff_integrable_sq continuous_id.aestronglyMeasurable).mpr p.source_moment.1 |>.integrable
      (by norm_num)
  have hP : Integrable P p.source :=
    ((integrable_const a).sub hi').sub (integrable_const _)
  have hc : c ≤ 0 := by
    rw [show c=deriv bell (y+β)*boundSlope a from rfl,(bell_diff _).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (by linarith only [hy,(band_data hw).2.1]) (positive_bell _).le) hs.le
  have hh : 0 ≤ ∫ x in E, c*P x ∂p.source := by
    rw [integral_const_mul]
    exact mul_nonneg_of_nonpos_of_nonpos hc (band_integral hp hw)
  rw [mass_const]
  apply (le_add_of_nonneg_right hh).trans
  rw [←integral_add (integrable_const _) (hP.const_mul c).integrableOn]
  apply setIntegral_mono_on ((integrable_const _).add (hP.const_mul c)).integrableOn
    (piece_int ht.1.sig p _ _).integrableOn measurableSet_Ioc
  intro x hx
  rw [piece,indicator_of_mem (show x ∈ Iic (a+q) from by
    exact hx.2.trans (le_add_of_nonneg_right hf.nonneg))]
  exact tangent_point hy (band_data hw).2.1 hs hx.2
    (incoming_gain ht hk hi ⟨by linarith only [hl,hx.1],hx.2⟩) (hf.prior x hx.2)

theorem outward_piece (ht : T ∈ p.canonical)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hw : WeightBand a L β) (hy : 1 ≤ y) :
    p.source.real (Ioc a (a+q))*bell (y+β) ≤
      ∫ x in Ioc a (a+q), piece T (a+q) (a+y) x ∂p.source := by
  refine piece_lower ht.1.sig p measurableSet_Ioc (fun _ hx => hx.2) ?_
  intro x hx hx'
  obtain ⟨hl,hu⟩ := (frame_from ht hi ho).live x ⟨hx.1,hx'⟩
  constructor
  · linarith only [hl,(band_data hw).2.1]
  have hh := ho.slab (x-a) ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  simp only [sideValue,if_neg (show x-a ≠ q by linarith only [hx']),add_sub_cancel] at hh
  linarith only [hy,hh.2.2.1]


end Wits.Gaussian.V14.Geo.OuterTrial
