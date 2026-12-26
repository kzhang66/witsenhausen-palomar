/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRows34Credit

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows34Harm
open Parameters Local Local.Low TableBound Trace Packet Central Saving
open Saving.Hard.Price.Acc Saving.Hard.Price.Acc.Rows60Binary
set_option maxHeartbeats 35000000
set_option maxRecDepth 54000
set_option Elab.async false
variable {p : Parameters} {i j l r w g : ℕ} {V W d a x : ℝ}

def Size (V a : ℝ) : Prop :=
  1.40 ≤ a ∨ 1.30 ≤ a ∧ V ≤ 0.50 ∨ 1.20 ≤ a ∧ V ≤ 0.40

def proxy (d a : ℝ) := price (d-0.4) a - 0.000001

private theorem fit (h : Size V a) (hj : ¬ Safe V j) : step j+0.01 ≤ a := by
  rcases h with h|⟨h,hV⟩|⟨h,hV⟩
  · have hj' : j ≤ 139 := by by_contra! hc; exact hj (Or.inl hc)
    have hx : (j:ℝ) ≤ 139 := by exact_mod_cast hj'
    unfold step
    linarith only [hx,h]
  · have hj' : j ≤ 129 := by by_contra! hc; exact hj (Or.inr (Or.inl ⟨hc,hV⟩))
    have hx : (j:ℝ) ≤ 129 := by exact_mod_cast hj'
    unfold step
    linarith only [hx,h]
  have hj' : j ≤ 119 := by by_contra! hc; exact hj (Or.inr (Or.inr ⟨hc,hV⟩))
  have hx : (j:ℝ) ≤ 119 := by exact_mod_cast hj'
  unfold step
  linarith only [hx,h]

theorem usable (hv : V ≤ 0.62) (hd : 0.4 ≤ d) (ha : Size V a)
    (hh : V ≤ proxy d a+0.1664) (D : ℝ) :
    ∀ j < 800, ∃ t > 0, (costs (proxy d a) (d-0.4) j:ℝ)/10^9 ≤
      entryFloor false V d D t j := by
  intro j _
  by_cases h : Safe V j
  · obtain ⟨t,ht,he⟩ := harmonics hv h
    refine ⟨t,ht,?_⟩
    simp only [entryFloor, Bool.false_eq_true, if_false]
    rw [costs,Int.cast_max,Int.cast_zero,←max_div_div_right (by positivity),zero_div]
    apply max_le
    · apply le_max_of_le_right
      split
      · exact le_max_left _ _
      exact le_rfl
    apply le_max_of_le_left
    have hi := Int.floor_le ((price (d-0.4) (step j)-proxy d a-0.0000001)*10^9)
    unfold harmonicCell
    unfold price at hi ⊢
    linarith only [he,hi,hh]
  have hf := fit ha h
  have hz : 0 ≤ step j := by unfold step; positivity
  have hm : price (d-0.4) (step j) - proxy d a-0.0000001 ≤ 0 := by
    unfold proxy price
    linarith only [hz,mul_nonneg (sub_nonneg.mpr hf) (show 0 ≤ a + step j + 0.01 by linarith only [hf,hz]),
      mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ a - step j by linarith only [hf])]
  have hx : costs (proxy d a) (d-0.4) j = 0 := by
    unfold costs
    apply max_eq_left
    have hb := (Int.floor_le ((price (d-0.4) (step j)-proxy d a-0.0000001)*10^9)).trans (mul_nonpos_of_nonpos_of_nonneg hm (by norm_num : (0:ℝ) ≤ 10^9))
    exact_mod_cast hb
  refine ⟨1,one_pos,?_⟩
  rw [hx,Int.cast_zero,zero_div]
  simp only [entryFloor,Bool.false_eq_true,if_false]
  apply le_max_of_le_right
  split
  · exact le_max_left _ _
  exact le_rfl

private theorem far_formula (V d x : ℝ) :
    Saving.far V d x = V + 0.64*(x-d-4) + 0.04*rightPiece (d+8) x := by
  unfold Saving.far rightPiece
  rcases le_total (d+8) x with h|h
  · rw [max_eq_right (by linarith : d+8-x ≤ 0), max_eq_left (by linarith : 0 ≤ x-(d+8))]
    ring
  rw [max_eq_left (by linarith : 0 ≤ d+8-x), max_eq_right (by linarith : x-(d+8) ≤ 0)]
  ring

theorem harmonic_knot (ha : 0 ≤ a) (ha' : a ≤ 8) (hh : V ≤ proxy d a+0.1664) (i : ℕ) :
    savedCeil false V d (costs (proxy d a) (d-0.4)) i ≤ bound a (d-0.4) (Saving.knot i) := by
  refine le_trans ?_ (knot_bound false ha ha'
    (show proxy d a+0.000001 ≤ price (d-0.4) a by unfold proxy; linarith) i)
  simp only [savedCeil,Bool.false_eq_true,false_and,if_false]
  apply max_le_max le_rfl
  rw [far_formula,far_formula]
  have hs : rightPiece (d+8) (Saving.knot i) ≤ rightPiece (d-0.4+8) (Saving.knot i) := by
    unfold rightPiece
    apply pow_le_pow_left₀ (le_max_right _ _)
    exact max_le_max (by linarith) le_rfl
  linarith only [hh,hs]

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows34Harm
