/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoTranslated
public import WitsBenchmark.V14GeoTests

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
variable {P₀ : ℝ → ℝ} {M N D β G V : ℝ}

theorem source_halves (p : Parameters) (r : ℝ) :
    p.source (Iic r) ≠ 0 ∧ p.source (Iic r)ᶜ ≠ 0 := by
  constructor
  · intro hh
    have h := gaussianReal_absolutelyContinuous' 0 p.Vpos (measure_mono_null Iio_subset_Iic_self hh)
    simp at h
  rw [compl_Iic]
  intro hh
  have h := gaussianReal_absolutelyContinuous' 0 p.Vpos hh
  simp at h

theorem density_data (ht : T ∈ p.canonical) (r : ℝ) :
    Continuous (Packet.P p.source (Iic r) T) ∧ ∀ y, 0 < Packet.P p.source (Iic r) T y := by
  obtain ⟨ha,hb⟩ := source_halves p r
  letI := cond_isProbabilityMeasure ha
  letI : IsProbabilityMeasure (kept p.source (Iic r) T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  refine ⟨?_,P_pos ha hb ht.1.sig⟩
  unfold Packet.P
  simp_rw [density_eq]
  exact continuous_const.mul (continuous_const.mul
    (continuous_iff_continuousAt.mpr fun y => (Zderiv _ y).continuousAt))

theorem retained_overlap (hp : Continuous P₀) (hh : ∀ y, 0 < P₀ y)
    (hm : 0 < M) (hn : 0 < N)
    (hb : ∀ y ∈ Ici (a+1), M*φ (a-β) y ≤ P₀ y)
    (hd : d ≤ u-a) (hu : u-a ≤ D) (hx : 0 ≤ u-a+β) :
    M*(overlap (D+β) N - N*TableBound.Q (d-1)) ≤
    ∫ y in Ici (a+1), harm (P₀ y) (M*N*φ u y) := by
  let f := fun y => harm (M*φ (a-β) y) (M*N*φ u y)
  have hi : Integrable f := integrated (by unfold φ gaussianPDFReal; fun_prop)
    (fun y => mul_pos hm (phi_pos _ _)) u (mul_pos hm hn).le
  have hl : (∫ y in Iio (a+1), f y) ≤ M*N*TableBound.Q (d-1) := by
    have h1 : TableBound.Q (u-a-1) ≤ TableBound.Q (d-1) :=
      measureReal_mono (Ici_subset_Ici.mpr (by linarith))
    apply le_trans _ (mul_le_mul_of_nonneg_left h1 (mul_pos hm hn).le)
    rw [← below_one,← integral_const_mul]
    exact setIntegral_mono_on hi.integrableOn
      (((integrable_gaussianPDFReal u 1).const_mul (M*N)).integrableOn)
      measurableSet_Iio (fun y _ => (sum_harm (mul_pos hm (phi_pos _ _))
        (mul_pos (mul_pos hm hn) (phi_pos u y)).le).2)
  have ht := integral_add_compl measurableSet_Iio (s:=Iio (a+1)) hi
  rw [compl_Iio] at ht
  have he : (∫ y, f y) = M*overlap (u-a+β) N := by
    rw [show u-a+β = u-(a-β) by ring]
    exact shifted_overlap hm _ _ _
  have hj := overlap_decreases hn hx (show u-a+β ≤ D+β by linarith)
  have hk : (∫ y in Ici (a+1), f y) ≤ ∫ y in Ici (a+1), harm (P₀ y) (M*N*φ u y) := by
    exact setIntegral_mono_on hi.integrableOn (integrated hp hh u (mul_pos hm hn).le).integrableOn
      measurableSet_Ici (fun y hy => lower_harm (mul_pos hm (phi_pos _ _))
        (mul_pos (mul_pos hm hn) (phi_pos u y)).le (hb y hy))
  linarith only [ht,he,hk,hl,mul_le_mul_of_nonneg_left hj hm.le]

theorem pressure_product {A B' : ℝ} (hA : 0 ≤ A) (hh : B' ≤ A) (hv : d ≤ v)
    (hx : 0 ≤ x) (hz : z ≤ x) :
    (max z 0)^2*B' - v ≤ x^2*A - d := by
  refine sub_le_sub ?_ hv
  exact le_trans (mul_le_mul_of_nonneg_left hh (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_max_right _ _) (max_le hz hx) 2) hA)

/-- The lower envelope for P is an explicit hypothesis of the pressure calculation. -/
theorem pressure (ht : T ∈ p.canonical)
    (hc : ComparisonAt p T a r) (hx : OutCut (R (p.fit T)) T a r)
    (ho : Outgoing (R (p.fit T)) a r u) (hm : 0 < M) (hn : 0 < N)
    (hb : ∀ y ∈ Ici (a+1), M*φ (a-β) y ≤ Packet.P p.source (Iic r) T y)
    (hβ : 0 ≤ β) (hd : d ≤ u-a) (hu : u-a ≤ D)
    (hG : gamma (r-a) ≤ G) (hv : R (p.fit T) u ≤ V) :
    M*((max (d-G) 0)^2*(overlap (D+β) N-N*TableBound.Q (d-1))-N*V) ≤
      Packet.L p.source (Iic r) T (p.fit T) := by
  obtain ⟨hp,hh⟩ := density_data ht r
  have hu' := ho.1
  have hm' := mul_pos hm hn
  have h1 := retained_overlap hp hh hm hn hb hd hu (by linarith)
  have h2 := hc.2.2 u ho.2.1 (by linarith only [hu',hx.2.2.2.2.2.2.2.1]) (M*N) hm'.le
  have h3 := gamma_spec (show r-a ∈ Icc (0:ℝ) 4.2 from
    ⟨by linarith [hx.1.1],by linarith [hx.1.2]⟩)
  have h4 := pressure_product (setIntegral_nonneg measurableSet_Ici
    (fun y _ => (sum_harm (hh y) (mul_pos hm' (phi_pos u y)).le).1)) h1
    (mul_le_mul_of_nonneg_left hv hm'.le)
    (show 0 ≤ u-(a+gamma (r-a)) by linarith only [hu',h3.1.2])
    (show d-G ≤ u-(a+gamma (r-a)) by linarith)
  exact (le_of_eq (by ring)).trans (h4.trans h2)

end Wits.Gaussian.V14.Geo
