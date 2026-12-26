/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracBill_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open Real (exp)
noncomputable section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 36000000
set_option maxRecDepth 1600
variable {x y z d q w t u v a b k l c e L H : ℝ}

theorem bill_bound {b q w l h s t r : ℕ} (hw : w ≤ 100)
    (hv : bill b q w l h s t r < scale*mesh)
    (hd : 0 < d) (hb : d ≤ (b:ℝ)/mesh) (hw' : ladder z=(w:ℝ)/100)
    (hl : (l:ℝ)/twice ≤ |z-d/2|) (hh : |z-d/2| ≤ (h:ℝ)/twice)
    (hs : (s:ℝ)/scale ≤ G (d*(z-d/2))) (ht : F (d*(z-d/2)) ≤ (t:ℝ)/scale)
    (hr : TableBound.bell z ≤ (r:ℝ)/scale) :
    0 < penalty d ((q:ℝ)/100) z ∧ quotient d ((q:ℝ)/100) z * TableBound.bell z ≤
      (bill b q w l h s t r:ℝ)/scale := by
  let D := front b w l s-back b q w
  have hd' : D ≠ 0 := by
    intro he
    simp only [bill,show front b w l s-back b q w=0 from he,if_true,lt_self_iff_false] at hv
  have hnn : back b q w ≤ front b w l s := le_of_not_gt fun h =>
    hd' (Nat.sub_eq_zero_of_le h.le)
  have hhD : 0 < (D:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd'
  let A := (1-(w:ℝ)/100)+((b:ℝ)/mesh)^2*(((l:ℝ)/twice)^2*((s:ℝ)/scale)-
    (1/2+((q:ℝ)/100)*(w/100)))
  have hA : (D:ℝ) = ((mesh:ℝ)^2*twice^2*scale)*A := by
    rw [show (D:ℝ)=(front b w l s:ℝ)-(back b q w:ℝ) from Nat.cast_sub hnn,
      front_eq _ _ _ _ hw, back_eq]
    unfold A;ring
  have hAp : 0 < A := by
    have hz := hhD
    rw [hA] at hz
    exact pos_of_mul_pos_right hz (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) scale_pos.le)
  have hu : (w:ℝ)/100 ≤ 1 := by rw [div_le_one (by norm_num : (0:ℝ)<100)];exact_mod_cast hw
  obtain ⟨hp,hu'⟩ := major_formula hd hb hu (q := (q:ℝ)/100) rfl rfl hw' (div_nonneg (Nat.cast_nonneg _) twice_pos.le) hl hh
    (div_nonneg (Nat.cast_nonneg _) scale_pos.le) hs ht hAp
  refine ⟨hp,le_trans (mul_le_mul hu' hr (show 0 ≤ TableBound.bell z from gaussianPDFReal_nonneg ..) (div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)) hAp.le)) ?_⟩
  have hi := round_up (b^2*h^2*t^2*r) (scale*D) (by rw [Nat.cast_mul];exact mul_pos scale_pos hhD)
  have he : bill b q w l h s t r = b^2*h^2*t^2*r/(scale*D)+1 := by
    unfold bill
    exact if_neg hd'
  rw [← he] at hi
  push_cast at hi
  rw [hA] at hi
  rw [div_mul_eq_mul_div,div_le_div_iff₀ hAp scale_pos]
  norm_num [mesh,twice,scale] at hi ⊢
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 82944000000000000000000000000000000000000)
  convert hi using 1 <;> ring_nf

end Wits.Gaussian.Local.Low.GridBound
