/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PracRuleRounded

@[expose] public section

/-! ### PracRuleInside65 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

set_option maxHeartbeats 25000000
set_option maxRecDepth 15000

def InRange (cs : List Piece) := ∀ c ∈ cs, size c.2.2 ≤ 64.99

theorem inner_positive : InRange pieces := by
  unfold InRange
  simp only [pieces,List.mem_cons,List.not_mem_nil,or_false]
  rintro c (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;>
    norm_num [pc0,pc1,pc2,pc3,pc4,pc5,pc6,pc7,pc8,size,abs_div]

theorem inner_reference : InRange (doubled pieces) := by
  intro c hc
  rw [doubled,List.mem_append,List.mem_reverse,List.mem_map] at hc
  rcases hc with ⟨d,hd,rfl⟩ | h
  · rw [negative]
    change size (flipCoeff 0 d.2.2) ≤ 64.99
    rw [(flip_size _ _).1]
    exact inner_positive d hd
  exact inner_positive c h

theorem inner_anchor : InRange cellsD := by
  intro c hc
  rw [cellsD,List.mem_map] at hc
  obtain ⟨d,hd,rfl⟩ := hc
  simp only [arcRows,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [restoreCell,decimal,arcScale,size,abs_div]

theorem inside_signal {cs : List Piece} (h : InRange cs) {c : Piece} (hc : c ∈ cs) (d : Node) :
    |snapped (out c d)| ≤ 65 := by
  have he : |out c d| ≤ 64.99 := (cheb_abs _ _ _).trans (h c hc)
  have ha := (abs_sub_abs_le_abs_sub (snapped (out c d)) (out c d)).trans (round_width _)
  linarith only [he,ha,unit_small]

end Wits.Gaussian.Reference.Rule
end
end

/-! ### PracRuleMid -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

variable {d e : ℝ → ℝ}

theorem lower_tangent (hd : ∀ z, HasDerivAt f (d z) z) (hm : Monotone d) (x y : ℝ) :
    d x * (y-x) ≤ f y-f x := by
  have hf := continuous_iff_continuousAt.mpr (fun z => (hd z).continuousAt)
  rcases lt_trichotomy x y with h|h|h
  · obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope f d h hf.continuousOn (fun a _ => hd a)
    exact (le_div_iff₀ (sub_pos.mpr h)).mp ((hm hz.1.le).trans_eq he)
  · simp [h]
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope f d h hf.continuousOn (fun a _ => hd a)
  have hh := (div_le_iff₀ (sub_pos.mpr h)).mp (he.symm.trans_le (hm hz.2.le))
  linarith only [hh]

theorem quad_major (hd : ∀ z, HasDerivAt f (d z) z)
    (he : ∀ z, HasDerivAt d (e z) z) (hb : ∀ z, e z ≤ B) (x y : ℝ) :
    f y ≤ f x + d x*(y-x) + B/2*(y-x)^2 := by
  let h (z : ℝ) := B/2*z^2 - f z
  let dh (z : ℝ) := B*z - d z
  have hh (z) : HasDerivAt h (dh z) z := by
    unfold h dh
    convert (((hasDerivAt_id' z).pow 2).const_mul (B/2)).fun_sub (hd z) using 1
    ring
  have ht (z) : HasDerivAt dh (B-e z) z := by
    simpa only [mul_one] using (((hasDerivAt_id' z).const_mul B).fun_sub (he z))
  have hm := monotone_of_deriv_nonneg (f:=dh) (fun z => (ht z).differentiableAt)
    (fun z => by rw [(ht z).deriv];exact sub_nonneg.mpr (hb z))
  have ha := lower_tangent hh hm x y
  unfold h dh at ha
  linarith only [ha]

theorem mid_upper (hd : ∀ z, HasDerivAt f (d z) z)
    (he : ∀ z, HasDerivAt d (e z) z) (hb : ∀ z, e z ≤ B) (x : ℝ) :
    (∫ y in (x-1/2)..(x+1/2), f y) ≤ f x+B/24 := by
  let p (y : ℝ) := f x + d x*(y-x) + B/2*(y-x)^2
  let P (y : ℝ) := f x*(y-x) + d x/2*(y-x)^2 + B/6*(y-x)^3
  have hP (y : ℝ) : HasDerivAt P (p y) y := by
    have hh := (hasDerivAt_id' y).sub_const x
    unfold P p
    convert ((hh.const_mul (f x)).add ((hh.pow 2).const_mul (d x/2))).add
      ((hh.pow 3).const_mul (B/6)) using 1
    ring
  have hf := continuous_iff_continuousAt.mpr (fun z => (hd z).continuousAt)
  have hi := (show Continuous p by unfold p;fun_prop).intervalIntegrable (μ:=volume) (x-1/2) (x+1/2)
  refine (intervalIntegral.integral_mono_on (by linarith) (hf.intervalIntegrable _ _) hi
    (fun y _ => quad_major hd he hb x y)).trans_eq ?_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hP y) hi]
  unfold P
  ring

end Wits.Gaussian.Reference.Rule
end
end
