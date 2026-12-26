/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracPocketTail

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Scatter.Narrow
set_option maxHeartbeats 5800000
set_option maxRecDepth 6200
open Low Low.Rise Low.Incoming
open Parameters Trace
open Real (exp)
variable {w b t v d z x y a m n D e r k l g B W A X Y : ℝ}
variable {s : Side} {p : Parameters} {T F : ℝ → ℝ} {f : Spec}
variable {i j : ℕ} {q u h : ℤ}

theorem register (hf : Fits f s w) (hw : 0 < w) (hc : w ≤ 0.52) (i : ℕ) :
    (∫ z in (0:ℝ)..atGrid i, expense s w z) ≤ result (tile (chargeCell f) 0 i) := by
  have hi := expense_int s hw hc
  induction i with
  | zero => simp [atGrid,mm,result,tile]
  | succ i ih =>
    have hs : tile (chargeCell f) 0 (i+1) =
        tile (chargeCell f) 0 i + chargeCell f i := by simp [tile,List.range_succ]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hi.intervalIntegrable (b:=atGrid i)) hi.intervalIntegrable,hs,
      show ∀ x y, result (x+y) = result x+result y by
        intro x y;unfold result;rw [Int.cast_add,add_div]]
    apply add_le_add ih
    rw [intervalIntegral.integral_of_le (by rw [grid_next];linarith),integral_Ioc_eq_integral_Ioo]
    refine le_trans (le_of_eq ?_) (cell_estimate hf hw hc i)
    apply setIntegral_congr_fun measurableSet_Ioo
    intro z hz
    have hp : 0 ≤ atGrid i := by unfold atGrid mm;positivity
    rw [expense,indicator_of_mem (show z ∈ Ioi (0:ℝ) from lt_of_le_of_lt hp hz.1)]

theorem budget_split (s : Side) (hw : 0 < w) (hc : w ≤ 0.52) :
    budget s w = (∫ z in (0:ℝ)..8, expense s w z)+(∫ z in Ioi (8:ℝ), expense s w z) := by
  have he : budget s w = ∫ z, expense s w z := by
    rw [budget,← integral_indicator measurableSet_Ioi,(Resolution.unit_pdf _).2]
    rfl
  have hi := expense_int s hw hc
  rw [he,← integral_add_compl (measurableSet_Iic (a:=(8:ℝ))) hi,compl_Iic]
  congr 1
  rw [intervalIntegral.integral_of_le (by norm_num)]
  have he' : Iic (8:ℝ) = Iic 0 ∪ Ioc 0 8 := by
    ext t
    simp only [mem_union,mem_Iic,mem_Ioc]
    constructor
    · intro h;rcases le_or_gt t 0 with h0|h0
      · exact Or.inl h0
      exact Or.inr ⟨h0,h⟩
    rintro (h|h)
    · linarith only [h]
    exact h.2
  have hd : Disjoint (Iic (0:ℝ)) (Ioc 0 8) :=
    disjoint_left.mpr (fun _ hx hy => not_lt_of_ge (mem_Iic.mp hx) hy.1)
  have hz : (∫ z in Iic (0:ℝ), expense s w z) = 0 := by
    suffices (∫ z in Iic (0:ℝ), expense s w z) = ∫ _z in Iic (0:ℝ), (0:ℝ) by simpa using this
    apply setIntegral_congr_fun measurableSet_Iic
    intro z h
    rw [expense,indicator_of_notMem (show z ∉ Ioi (0:ℝ) from not_lt_of_ge (mem_Iic.mp h)),zero_mul]
  rw [he',setIntegral_union hd measurableSet_Ioc hi.integrableOn hi.integrableOn,hz,zero_add]

theorem certified (hf : Fits f s w) (hw : 0 < w) (hc : w ≤ 0.52)
    (hb : s.back ≤ 2*w) (hr : receipt f q = true) : budget s w ≤ micro q := by
  have hh := register hf hw hc 800
  rw [show atGrid 800=8 by norm_num [atGrid,mm]] at hh
  rw [budget_split s hw hc]
  apply le_trans (add_le_add hh (tail_integral hw hc hb))
  simp only [receipt,decide_eq_true_eq] at hr
  have he := (Int.cast_le (R:=ℝ)).mpr hr
  simp only [Int.cast_mul,Int.cast_add,Int.cast_pow,Int.cast_ofNat] at he
  unfold result micro;linarith only [he]

end Wits.Gaussian.Local.Scatter.Narrow
