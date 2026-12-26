/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracPocketDebit

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Scatter.Narrow
set_option maxHeartbeats 5800000
set_option maxRecDepth 6200
open Low Low.Rise Low.Incoming
open Parameters Trace
open TableBound hiding val point
open Real (exp)
variable {w b t v d z x y a m n D e r k l g B W A X Y : ℝ}
variable {s : Side} {p : Parameters} {T F : ℝ → ℝ} {f : Spec}
variable {i j : ℕ} {q u h : ℤ}

theorem ell_nn (s : Side) (hw : 0 ≤ w) (hz : 0 ≤ z) : 0 ≤ ell s w z := by
  have h1 := L_nonnegative s hw hz
  have h2 := N_nonnegative s hw z
  unfold ell sideLoss
  split
  · unfold fee;positivity
  exact mul_nonneg (le_max_right _ _) h1

theorem loss_cover (hf : Fits f s w) (hw : 0 ≤ w) (hc : w ≤ 0.52)
    (hh : 0 ≤ mm h) (hz : mm h ≤ z) (hz' : z < mm q)
    (hstep : h < 1000 → mm q ≤ 1) :
    ell s w z ≤ unit (lossInt f h q) := by
  have hz0 := hh.trans hz
  have hl := top_L hf hw hz0 hz'.le
  have hl' := L_nonnegative s hw hz0
  unfold lossInt ell sideLoss
  by_cases h' : h < 1000
  · have h1 := hstep h'
    rw [if_pos h',if_pos (hz'.trans_le h1),fee_scale,hf.width]
    exact inner_fee hw hh hz hz'.le h1 hl' (N_nonnegative s hw _) hl
      (top_N hf hw hc hh hz hz'.le h1)
  have h0 : 1 ≤ mm h := by
    have he : (1000:ℝ) ≤ h := by exact_mod_cast le_of_not_gt h'
    unfold mm;linarith only [he]
  rw [if_neg h',if_neg (not_lt.mpr (h0.trans hz)),face_scale]
  exact outer_fee h0 hz hz'.le
    ((lower_id hf hc q).trans (sub_le_sub_left hz'.le _)) hl' hl

def atGrid (i : ℕ) := mm (10*(i:ℤ))

theorem grid_next (i : ℕ) : atGrid (i+1)=atGrid i+0.01 := by
  unfold atGrid mm;push_cast;ring

theorem cell_cover (hf : Fits f s w) (hw : 0 ≤ w) (hc : w ≤ 0.52)
    (hz : z ∈ Ioo (atGrid i) (atGrid (i+1))) :
    ell s w z * bell z ≤ mass (chargeCell f i) := by
  have hh : 0 ≤ mm (10*(i:ℤ)) := by unfold mm;positivity
  have hz' : z < mm (10*(i:ℤ)+10) := by
    have he := hz.2
    simp only [atGrid,Int.natCast_add,Int.natCast_one,mul_add,mul_one] at he
    exact he
  have h0 := loss_cover hf hw hc hh hz.1.le hz' (fun h => by
    have h' : (10:ℝ)*i+10 ≤ 1000 := by exact_mod_cast (show 10*(i:ℤ)+10 ≤ 1000 by omega)
    unfold mm;push_cast;linarith only [h'])
  have h1 := top_bell hh hz.1.le
  refine (mul_le_mul h0 h1 (gaussianPDFReal_nonneg ..)
    ((ell_nn s hw (hh.trans hz.1.le)).trans h0)).trans (le_of_eq ?_)
  unfold mass chargeCell unit val
  rw [Int.cast_mul]
  ring

theorem cell_estimate (hf : Fits f s w) (hw : 0 < w) (hc : w ≤ 0.52) (i : ℕ) :
    (∫ z in Ioo (atGrid i) (atGrid (i+1)), ell s w z * bell z) ≤ result (chargeCell f i) := by
  have hi : IntegrableOn (fun z => ell s w z * bell z) (Ioi (0:ℝ)) := by
    have he := (ell_int s hw hc).integrable_indicator measurableSet_Ioi
    have hh := (Resolution.unit_pdf _).1.mp he
    rw [← integrable_indicator_iff measurableSet_Ioi]
    refine hh.congr ?_
    filter_upwards with z
    by_cases hz : 0 < z <;> simp [hz]
  have hd : atGrid i ≤ atGrid (i+1) := by rw [grid_next];linarith
  have hz : 0 ≤ atGrid i := by unfold atGrid mm;positivity
  have hl : IntegrableOn (fun _ : ℝ => mass (chargeCell f i)) (Ioo (atGrid i) (atGrid (i+1))) :=
    (continuous_const.integrableOn_Icc (μ:=volume)).mono_set Ioo_subset_Icc_self
  refine le_trans (setIntegral_mono_on (hi.mono_set
    (show Ioo (atGrid i) (atGrid (i+1)) ⊆ Ioi (0:ℝ) from
      fun z h => mem_Ioi.mpr (lt_of_le_of_lt hz h.1))) hl measurableSet_Ioo
    (fun _ h => cell_cover hf hw.le hc h)) (le_of_eq ?_)
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hd,
    intervalIntegral.integral_const,smul_eq_mul,grid_next]
  unfold mass result;ring

end Wits.Gaussian.Local.Scatter.Narrow
