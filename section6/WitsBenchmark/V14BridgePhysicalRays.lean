/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeTailRays
public import Wits.Compactness

@[expose] public section

/- The mass in the observation density is the unnormalized mass on D.
   In particular, it is not the prior conditioned on the exterior. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Allocation
open Parameters
set_option maxHeartbeats 1600000
set_option maxRecDepth 4200
variable {p : Parameters} {T : ℝ → ℝ} {D : Set ℝ}

def innerObs (p : Parameters) (D : Set ℝ) (T : ℝ → ℝ) (y : ℝ) :=
  p.source.real D * density ((cond p.source D).map T) y
def innerFit (p : Parameters) (D : Set ℝ) (T : ℝ → ℝ) :=
  post ((cond p.source D).map T)
def inside (p : Parameters) (D : Set ℝ) (T : ℝ → ℝ) :=
  p.source.real D * J (cond p.source D) (p.k^2) T (innerFit p D T)

theorem compatible (ha : Admissible p.source T (p.fit T)) (hd : p.source D ≠ 0) :
    Model (innerObs p D T) (innerFit p D T) (p.fit T) ∧
    Admissible (cond p.source D) T (p.fit T) := by
  haveI := cond_isProbabilityMeasure hd
  haveI := (Measure.isProbabilityMeasure_map_iff (μ:=p.source) ha.sig.aemeasurable).mpr inferInstance
  haveI := (Measure.isProbabilityMeasure_map_iff (μ:=cond p.source D) ha.sig.aemeasurable).mpr inferInstance
  obtain ⟨h₂,hν,_⟩ := signal_moment p.source_moment.1 ha
  have hc : Admissible (cond p.source D) T (p.fit T) :=
    Packet.moment_policy (Packet.cond_integrable hd p.source_moment.1) ha.sig
      (Packet.cond_integrable hd h₂) (post_cont _) (Real.sqrt_nonneg _) (post_growth hν)
  refine ⟨⟨fun y => mul_pos (ENNReal.toReal_pos hd (measure_ne_top _ _)) (density_pos _ y),
    ?_,ha.recv,fun v => R_integrable (post_cont _) (Real.sqrt_nonneg _) (post_growth hν) v⟩,hc⟩
  have hp := (proj_integrable hc.recv (law_risk hc).1).const_mul (p.source.real D)
  apply hp.congr
  filter_upwards with y
  unfold lost innerObs innerFit
  ring

theorem account (ha : Admissible p.source T (p.fit T)) (hd : p.source D ≠ 0)
    (hm : MeasurableSet D) :
    p.cost T (p.fit T)-inside p D T =
    (∫ y, lost (innerObs p D T) (innerFit p D T) (p.fit T) y) +
      sideCost p.source (p.k^2) T (p.fit T) Dᶜ := by
  haveI := cond_isProbabilityMeasure hd
  haveI := (Measure.isProbabilityMeasure_map_iff (μ:=cond p.source D) ha.sig.aemeasurable).mpr inferInstance
  have hc := (compatible ha hd).2
  have h₀ (F : ℝ → ℝ) : (∫ x in D, F x ∂p.source) = p.source.real D*∫ x, F x ∂cond p.source D := by
    have hn := (ENNReal.toReal_pos hd (measure_ne_top _ _)).ne'
    rw [ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,
      smul_eq_mul,Measure.real,←mul_assoc,mul_inv_cancel₀ hn,one_mul]
  have h₁ : (∫ y, lost (innerObs p D T) (innerFit p D T) (p.fit T) y) =
      p.source.real D*∫ y, (p.fit T y-post ((cond p.source D).map T) y)^2 *
        density ((cond p.source D).map T) y := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    unfold lost innerObs innerFit
    ring
  rw [Parameters.cost,J_row ha,←integral_add_compl hm (row_int ha _),h₀,←J_row hc,
    projection_formula (Packet.cond_integrable hd p.source_moment.1) hc,h₁,inside,
    sideCost,innerFit]
  ring

theorem discard (ha : Admissible p.source T (p.fit T)) (hd : p.source D ≠ 0)
    (hm : MeasurableSet D) : inside p D T ≤ p.cost T (p.fit T) := by
  rw [← sub_nonneg,account ha hd hm]
  exact add_nonneg (integral_nonneg fun y =>
    mul_nonneg ((compatible ha hd).1.pos y).le (sq_nonneg _))
    (integral_nonneg fun x => add_nonneg (mul_nonneg p.Kpos.le (sq_nonneg _)) (R_nn _ _))

def twoSides (p : Parameters) (D : Set ℝ) (T : ℝ → ℝ) (c : ℝ) : Prop :=
  ∃ (r : Ray p.source (p.k^2) T (innerObs p D T) (innerFit p D T) (Ioi 0))
    (s : Ray p.source (p.k^2) T (innerObs p D T) (innerFit p D T) (Ioi 0)ᶜ),
    Disjoint r.states s.states ∧ r.states ∪ s.states ⊆ Dᶜ ∧ c ≤ r.sum ∧ c ≤ s.sum

theorem physical (ha : Admissible p.source T (p.fit T)) (hd : p.source D ≠ 0)
    (hm : MeasurableSet D) {c : ℝ} (hc : twoSides p D T c) :
    2*c ≤ p.cost T (p.fit T)-inside p D T := by
  obtain ⟨r,s,h₁,h₂,h₃,h₄⟩ := hc
  rw [account ha hd hm,two_mul]
  exact (add_le_add h₃ h₄).trans (both r s measurableSet_Ioi h₁ h₂ p.Kpos.le (compatible ha hd).1 ha)

end Wits.Gaussian.V14.Allocation
