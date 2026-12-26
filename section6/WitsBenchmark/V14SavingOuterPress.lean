/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingOuterOdds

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


variable {g N : ℝ} {E : Set ℝ} {B : ℝ → ℝ}

def barrierCost (g : ℝ) (B : ℝ → ℝ) (z : ℝ) :=
  φ 0 z * barrier (g*B z/(1+B z)) (-z) ^ 2
def dualCost (N : ℝ) (B : ℝ → ℝ) (z : ℝ) := φ 0 z * (N*B z/(B z+N))

theorem barrier_cost (ht : T ∈ p.canonical) (ho : Opt (p.k^2) (R (p.fit T)) r u)
    (hg : 0 < g) (hgap : g ≤ u-leftSignal T r) (he : MeasurableSet E)
    (hz : ∀ z ∈ E, z < 0) (hn : ∀ z, 0 < B z)
    (hb : ∀ z ∈ E, B z ≤ prob p.source (Iic r) T u z) :
    (∫ z in E, barrierCost g B z) ≤ R (p.fit T) u := by
  haveI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have hc : Continuous (p.fit T) := post_cont _
  have hr : 0 ≤ 2*p.σ := by have := p.hs; positivity
  let d := fun z => p.fit T (u+z)-u
  have hm : Measurable d := by unfold d;fun_prop
  have hi : Integrable (fun z => (0-d (0+z))^2) noise := by
    simpa [d,noise] using R_integrable hc hr (Remote.canonical_policy ht).recv u
  have hh : R (p.fit T) u = R d 0 := by simp [R,d]
  rw [hh,translated 0 hm]
  have hv := translated_int 0 hm hi
  refine le_trans ?_ (setIntegral_le_integral (s:=E)
    hv (.of_forall (fun z => mul_nonneg (sq_nonneg _) (phi_pos _ _).le)))
  refine integral_mono_of_nonneg (.of_forall (fun z =>
    mul_nonneg (phi_pos _ _).le (sq_nonneg _))) hv.integrableOn ?_
  filter_upwards [ae_restrict_mem he] with z hz'
  rw [barrierCost,mul_comm,show 0-d z = u-p.fit T (u+z) by unfold d;ring]
  apply mul_le_mul_of_nonneg_right _ (phi_pos _ _).le
  have hu := (trace_bound ht ho hg hgap (hn z) (hb z hz') (hz z hz')).trans
    (max_le (le_abs_self _) (abs_nonneg _))
  simpa only [sq_abs] using! pow_le_pow_left₀ (le_max_right _ _) hu 2

theorem dual_point (hn : 0 < N) (hv : 0 < B z)
    (hb : B z ≤ prob p.source (Iic r) T u z) :
    dualCost N B z ≤ harm (Packet.P p.source (Iic r) T (z+u)) (N*φ u (z+u)) := by
  have hh := (le_div_iff₀ (phi_pos _ _)).mp hb
  rw [add_comm u z] at hh
  rw [shifted_φ,sub_self]
  apply le_trans _ (lower_harm (mul_pos hv (phi_pos _ _)) (mul_pos hn (phi_pos _ _)).le hh)
  rw [dualCost,harm,←add_mul]
  have hp := phi_pos 0 z
  exact le_of_eq (by field_simp)

theorem dual_integral (ht : T ∈ p.canonical)
    (hn : 0 < N) (he : MeasurableSet E) (hv : ∀ z, 0 < B z)
    (hb : ∀ z ∈ E, B z ≤ prob p.source (Iic r) T u z) :
    (∫ z in E, dualCost N B z) ≤
      ∫ y, harm (Packet.P p.source (Iic r) T y) (N*φ u y) := by
  obtain ⟨hp,hh⟩ := density_data ht r
  have hi := (integrated hp hh u hn.le).comp_add_right u
  conv_rhs => rw [← integral_add_right_eq_self _ u]
  refine le_trans ?_ (setIntegral_le_integral (s:=E) hi
    (.of_forall (fun z => (sum_harm (hh _) (mul_pos hn (phi_pos _ _)).le).1)))
  refine integral_mono_of_nonneg (.of_forall (fun z =>
    mul_nonneg (phi_pos _ _).le (div_pos (mul_pos hn (hv z)) (add_pos (hv z) hn)).le))
    hi.integrableOn ?_
  filter_upwards [ae_restrict_mem he] with z hz
  exact dual_point hn (hv z) (hb z hz)


end Wits.Gaussian.V14.Geo.OuterTrial
