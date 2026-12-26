/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V13EndPathKProfile

@[expose] public section

/-! ### V13EndPathKMeasure -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}

abbrev Label := Fin 13 × ℝ
def sourcePdf (y : ℝ) := unitFactor/5*sourceShape y
def switchSet (θ : ℝ) (v : Fin 14 → ℝ) (i : Fin 13) :=
  Ioc (displaced θ v i.castSucc) (displaced θ v i.succ)
def localSource (θ : ℝ) (v : Fin 14 → ℝ) (i : Fin 13) :=
  (volume.restrict (switchSet θ v i)).withDensity (fun x => ENNReal.ofReal (sourcePdf x))
def indexed (θ : ℝ) (v : Fin 14 → ℝ) (i : Fin 13) : Measure Label :=
  (localSource θ v i).map (fun x => (i,x))
def combined (θ : ℝ) (v : Fin 14 → ℝ) : Measure Label := ∑ i, indexed θ v i
def realStart (θ : ℝ) (v : Fin 14 → ℝ) (p : Label) := raised θ v p.1 p.2
def direction (θ : ℝ) (v : Fin 14 → ℝ) (T : ℝ → ℝ) (p : Label) :=
  T p.2-realStart θ v p

theorem sourcePdf_pos (x : ℝ) : 0 < sourcePdf x :=
  mul_pos (div_pos norm_pos (by norm_num)) (Real.exp_pos _)

theorem sourcePdf_cont : Continuous sourcePdf := by unfold sourcePdf sourceShape;fun_prop

theorem local_integral (θ : ℝ) (v : Fin 14 → ℝ) (i : Fin 13) (g : Label → ℝ)
    (hg : Measurable g) :
    (∫ p, g p ∂indexed θ v i) =
      ∫ x in switchSet θ v i, sourcePdf x*g (i,x) := by
  unfold indexed localSource
  rw [integral_map (show Measurable (fun x : ℝ => (i,x)) by fun_prop).aemeasurable
      hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul sourcePdf_cont.measurable.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (.of_forall fun x => by
    simp only [ENNReal.toReal_ofReal (sourcePdf_pos x).le,smul_eq_mul])

theorem local_finite (θ : ℝ) (v : Fin 14 → ℝ) (i : Fin 13) :
    IsFiniteMeasure (localSource θ v i) := by
  apply (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1:ℝ)≠0)).mp
  unfold localSource
  refine (integrable_withDensity_iff_integrable_smul₀'
    sourcePdf_cont.measurable.ennreal_ofReal.aemeasurable
    (.of_forall fun x => ENNReal.ofReal_lt_top)).mpr ?_
  have he : (fun x => (ENNReal.ofReal (sourcePdf x)).toReal • (1:ℝ)) = sourcePdf := by
    funext x;rw [ENNReal.toReal_ofReal (sourcePdf_pos x).le,smul_eq_mul,mul_one]
  rw [he]
  exact sourcePdf_cont.integrableOn_Ioc

instance indexedFinite (θ : ℝ) (v : Fin 14 → ℝ) (i : Fin 13) :
    IsFiniteMeasure (indexed θ v i) := by
  haveI := local_finite θ v i
  unfold indexed;infer_instance

instance combinedFinite (θ : ℝ) (v : Fin 14 → ℝ) :
    IsFiniteMeasure (combined θ v) := by
  unfold combined;infer_instance

theorem mass_from_labels (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002) :
    weights (indexed θ v) = cellMass (displaced θ v) := by
  funext i
  have he := local_integral θ v i (fun _ => 1) measurable_const
  simp only [integral_const,smul_eq_mul,mul_one] at he
  rw [weights,he,cellMass,physicalMass,intervalIntegral.integral_of_le (proper_interval ht hv i).le]
  rfl

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathZMoreData -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}


set_option maxHeartbeats 125000000
set_option Elab.async false

def linearZ (i : Fin 13) := central (coeffRow i 1)
def quadratic (i : Fin 13) :=
  ∑ k : Fin 9, absRow (coeffRow i k.succ.succ)*(k.val+2)^2
def restZ (i : Fin 13) :=
  ∑ k : Fin 9, absRow (coeffRow i k.succ.succ)

theorem linear_check : ∀ i : Fin 13, movement (coeffRow i 1)*1000 ≤ 11*arcScale ∧
    116*(arcScale:ℤ) ≤ linearZ i*1000 ∧ linearZ i*1000 ≤ 136*(arcScale:ℤ) ∧
    quadratic i*100 ≤ arcScale ∧ 1000*restZ i ≤ 3*arcScale := by decide +kernel

theorem displacement_check : ∀ i : Fin 13,
    (|2*central (coeffRow i 0)-(cutZ i.succ+cutZ i.castSucc)|+
      |2*linearZ i-(cutZ i.succ-cutZ i.castSucc)|)*1000 ≤ 9080*(arcScale:ℤ) := by decide +kernel

theorem amplitude_check : (∀ i : Fin 13,
    |central (coeffRow i 0)| *100 ≤ 4473*(arcScale:ℤ)) ∧
    4472*(arcScale:ℤ) ≤ -central (coeffRow 0 0)*100 ∧
    4472*(arcScale:ℤ) ≤ central (coeffRow 12 0)*100 := by decide +kernel

end Wits.Gaussian.V13.FixedPath
end
end
