/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingLeft
public import WitsBenchmark.V14SavingNearNoise
public import WitsBenchmark.V13ActTriangle_T_M
public import WitsBenchmark.V14GeoNorm_T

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


theorem tail_cap : noise.real (Iic (-1.45)) ≤ 0.25 := by
  have hn : noise.map (fun x => -x) = noise := Remote.reflect_map _
  have he : noise.real (Iic (-1.45)) = TableBound.Q 1.45 := by
    conv_lhs => rw [← hn]
    rw [Measure.real,Measure.map_apply (by fun_prop) measurableSet_Iic,
      show (fun x : ℝ => -x) ⁻¹' Iic (-1.45) = Ici 1.45 by ext;simp]
    rfl
  rw [he,TableBound.Q_area (by norm_num)]
  have hx : 0.9 ≤ unnorm true 1.45 :=
    le_trans (by norm_num [approx,element,baseTerm,Finset.sum_range_succ,Nat.factorial])
      (approx_bounds true 1 (x:=1.45) (by norm_num)).1
  have hy : 0.39 ≤ unitFactor := by
    have h := TableBound.normal_box.1
    norm_num [TableBound.prec,TableBound.cLow] at h
    linarith only [h]
  linarith only [mul_le_mul hy hx (by norm_num) norm_pos.le]

theorem F_control (ht : T ∈ p.canonical) (hj : 4.2 ≤ T r-leftSignal T r)
    (hr : R (p.fit T) (T r) ≤ 0.24) :
    Trace.F p.source (Iic r) T (T r) (-1.45) ≤ Real.sqrt (0.24/noise.real (Iic (-1.45))) ∧
    Trace.U p.source (Iic r) T (T r) (-1.45) < 3.3 := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have h₀ := (Remote.canonical_policy ht).opt r
  have hg : (0:ℝ) < 4.2 := by norm_num
  have hb := (lemma_E14 (Saving.pair ht) h₀ hg hj).1 (-1.45) (by norm_num)
  have hn := Saving.Near.survival (post_cont _) (post_mono _) (by have := p.hs;positivity)
    (Remote.canonical_policy ht).recv hr
  let b := Trace.F p.source (Iic r) T (T r) (-1.45)
  let P := noise.real (Iic (-1.45))
  have hP : 0.073 < P := tail_145
  have hn₁ : -4.2/2.30 < -Real.sqrt (0.24/P) := hn.1
  have hn₂ : -Real.sqrt (0.24/P) ≤ p.fit T (T r + -1.45)-T r := hn.2
  have hs : 0 ≤ Real.sqrt (0.24/P) := Real.sqrt_nonneg _
  have he' : 0.7 ≤ Real.sqrt (0.24/P) := by
    have hh : P ≤ 0.25 := tail_cap
    exact Real.le_sqrt_of_sq_le ((le_div_iff₀ (by linarith)).mpr (by linarith))
  have hf : b ≤ Real.sqrt (0.24/P) := by
    by_cases h : 1 ≤ 1.45*b
    · change barrier b _ ≤ _ at hb
      rw [barrier,max_eq_right (show 1- -(-1.45)*b ≤ 0 by linarith only [h]),
        zero_pow (by decide : 2 ≠ 0),zero_div,sub_zero] at hb
      exact le_trans (le_max_left _ _) (hb.trans (max_le (by linarith only [hn₂]) hs))
    exact le_trans (by linarith only [h]) he'
  refine ⟨hf,?_⟩
  have h₁ := (switch_order (Saving.pair ht) h₀ hj).1
  have h₂ := (Saving.left_input (p:=p) ht.1.sig h₁).1 (T r + -1.45)
  have h₃ : 0 < prob p.source (Iic r) T (T r) (-1.45) := div_pos
    (P_pos (Saving.split_mass p r).1 (Saving.split_mass p r).2 ht.1.sig _) (phi_pos _ _)
  have h₄ := mul_le_mul_of_nonneg_left h₂ h₃.le
  have h₅ : b < 1.83 := by linarith only [hf,hn₁]
  unfold b Trace.F at h₅
  rw [div_lt_iff₀ (by positivity)] at h₅
  unfold Trace.U at h₅ ⊢
  linarith only [h₄,h₅]


end Wits.Gaussian.V14.Geo.OuterTrial
