/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoSplit
public import WitsBenchmark.V14AdjacentTrace_M
public import WitsBenchmark.V14GeoPosterior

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

theorem near_amount (ht : T ∈ p.canonical) (hp : p.σ=5) (ha : a ∈ Icc (4:ℝ) 11.4)
    (hq : q ∈ Icc (1.5:ℝ) 4.2) (hw : Windows T a q) (hy : 1.5 ≤ y) :
    0.005*bell y ≤ ∫ x, piece T (a+q) (a+y) x ∂p.source := by
  have he := (source_value hp).le.trans (slab_mass hp ha hq.1)
  apply le_trans (mul_le_mul_of_nonneg_right he (show 0 ≤ bell y from (phi_pos 0 y).le))
  apply le_trans _ (setIntegral_le_integral (s := Ioc a (a+q))
    (piece_int ht.1.sig p _ _) (.of_forall fun x => piece_nn T _ _ _))
  have hh (x) (hx : x ∈ Ioc a (a+q)) (hr : x<a+q) :
      -(0:ℝ) ≤ T x-a ∧ T x-a ≤ y := by
    obtain ⟨h1,h2⟩ := hw.active x ⟨hx.1.le,hr⟩
    have h3 := gamma_spec (show x-a ∈ Icc (0:ℝ) 4.2 from
      ⟨by linarith [hx.1],by linarith [hx.2,hq.2]⟩)
    exact ⟨by linarith,by linarith [h3.1.2]⟩
  simpa only [add_zero] using piece_lower ht.1.sig p measurableSet_Ioc (fun _ h => h.2) hh

theorem loss_cap (ht : T ∈ p.canonical) (hw : Windows T a q) (hs : Split T a)
    (hy : 1.5 ≤ y) :
    (a-0.62)*(∫ x, piece T (a+q) (a+y) x ∂p.source) -
      (∫ x, T x*piece T (a+q) (a+y) x ∂p.source) ≤ 5.59*bell (y+5.59) := by
  have hi := (piece_int ht.1.sig p (a+q) (a+y)).const_mul (a-0.62)
  have hj := weighted_signal ht (a+q) (a+y)
  have hu : (∫ _x, 5.59*bell (y+5.59) ∂p.source) = 5.59*bell (y+5.59) := by
    rw [integral_const,probReal_univ,one_smul]
  rw [← integral_const_mul,← integral_sub hi hj,← hu]
  apply integral_mono_ae (hi.sub hj) (integrable_const _)
  filter_upwards [cutoff_ae p (a+q)] with x hx
  rw [Pi.sub_apply,← sub_mul]
  have h0 := mul_nonneg (by norm_num : (0:ℝ) ≤ 5.59) (show 0 ≤ bell (y+5.59) from (phi_pos 0 _).le)
  rcases le_or_gt x a with h1|h1
  · by_cases haz : x ∈ Iic (a+q)
    · rw [piece,indicator_of_mem haz]
      exact remote_deficit hy (hs x h1)
    simpa [piece,haz] using h0
  rcases lt_or_gt_of_ne hx with h2|h2
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith [(hw.active x ⟨h1.le,h2⟩).1])
      (piece_nn T _ _ _)) h0
  simpa [piece,show x ∉ Iic (a+q) from not_le.mpr h2] using h0

theorem posterior_lower (ht : T ∈ p.canonical) (hp : p.σ=5) (ha : a ∈ Icc (4:ℝ) 11.4)
    (hq : q ∈ Icc (1.5:ℝ) 4.2) (hw : Windows T a q) (hs : Split T a)
    (hy : 1.5 ≤ y) : -0.621 ≤ Packet.H p.source (Iic (a+q)) T (a+y)-a := by
  have h1 := near_amount ht hp ha hq hw hy
  have h2 := loss_cap ht hw hs hy
  have h3 := negligible hy
  rw [le_sub_iff_add_le]
  apply le_of_mul_le_mul_left _ ((density_data ht (a+q)).2 (a+y))
  rw [retained_first ht,prefix_integral ht.1.sig,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (tpos p _).le
  linarith only [h1,h2,h3]

end Wits.Gaussian.V14.Geo
