/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracTraceCurvature

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

variable {b : ℝ}

variable {q c μ₀ δ : ℝ}

variable {F : ℝ → ℝ}
def traceDebt (f F : ℝ → ℝ) (a y : ℝ) :=
  row 0.04 f y (F y) - 0.04*0.958*(y-a)^2

theorem derivative_debt (hf : Forced f) (ha : DifferentiableAt ℝ F x)
    (ho : Opt 0.04 f x (F x)) :
    HasDerivAt (traceDebt f F a) (0.08*((x-a)*0.042+a-F x)) x := by
  have h0 := (hf.diff (F x)).hasDerivAt.comp x ha.hasDerivAt
  have h1 := (((ha.hasDerivAt.sub (hasDerivAt_id' x)).pow 2).const_mul (0.04:ℝ)).add h0
  have h2 := ((((hasDerivAt_id' x).sub_const a).pow 2).const_mul (0.04*0.958:ℝ))
  have h3 := Wits.stationary ho (hf.diff _).hasDerivAt
  convert h1.sub h2 using 1
  · rfl
  simp only [Pi.sub_apply]
  push_cast
  linear_combination -(deriv F x)*h3

theorem debt_bound (hf : Forced f) (h0 : F a = a) (ha : a ∈ Icc l r) (hx : x ∈ Icc l r)
    (hh : ∀ z ∈ Icc l r, (Opt 0.04 f z (F z)) ∧ DifferentiableAt ℝ F z ∧ deriv F z < 0.042) :
    f a + 0.04*0.958*(x-a)^2 ≤ row 0.04 f x (F x) := by
  let d := fun y => 0.08*((y-a)*0.042+a-F y)
  let G := traceDebt f F a
  have hd (z : ℝ) (hz : z ∈ Icc l r) : HasDerivAt G (d z) z :=
    derivative_debt hf (hh z hz).2.1 (hh z hz).1
  have hcont : ContinuousOn G (Icc l r) := fun z hz => (hd z hz).continuousAt.continuousWithinAt
  have hfcont : ContinuousOn F (Icc l r) :=
    fun z hz => (hh z hz).2.1.continuousAt.continuousWithinAt
  have hG : G a ≤ G x := by
    rcases lt_trichotomy a x with h|h|h
    · have hsub := Icc_subset_Icc ha.1 hx.2
      obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope G d h (hcont.mono hsub)
        (fun z hz => hd z (hsub (Ioo_subset_Icc_self hz)))
      have hsub' := Icc_subset_Icc ha.1 (hz.2.le.trans hx.2)
      obtain ⟨y,hy,hy'⟩ := exists_hasDerivAt_eq_slope F (deriv F) hz.1 (hfcont.mono hsub')
        (fun y hy => (hh y (hsub' (Ioo_subset_Icc_self hy))).2.1.hasDerivAt)
      have hlt := (hh y (hsub' (Ioo_subset_Icc_self hy))).2.2
      rw [hy',h0,div_lt_iff₀ (sub_pos.mpr hz.1)] at hlt
      rw [eq_div_iff (sub_ne_zero.mpr h.ne')] at he
      have hz' : 0 ≤ d z := by unfold d;linarith only [hlt]
      linarith only [he,mul_nonneg hz' (sub_pos.mpr h).le]
    · rw [h]
    have hsub := Icc_subset_Icc hx.1 ha.2
    obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope G d h (hcont.mono hsub)
      (fun z hz => hd z (hsub (Ioo_subset_Icc_self hz)))
    have hsub' := Icc_subset_Icc (hx.1.trans hz.1.le) ha.2
    obtain ⟨y,hy,hy'⟩ := exists_hasDerivAt_eq_slope F (deriv F) hz.2 (hfcont.mono hsub')
      (fun y hy => (hh y (hsub' (Ioo_subset_Icc_self hy))).2.1.hasDerivAt)
    have hlt := (hh y (hsub' (Ioo_subset_Icc_self hy))).2.2
    rw [hy',h0,div_lt_iff₀ (sub_pos.mpr hz.2)] at hlt
    rw [eq_div_iff (sub_ne_zero.mpr h.ne')] at he
    have hz' : d z ≤ 0 := by unfold d;linarith only [hlt]
    linarith only [he,mul_nonpos_of_nonpos_of_nonneg hz' (sub_pos.mpr h).le]
  change traceDebt f F a a ≤ traceDebt f F a x at hG
  unfold traceDebt at hG
  rw [h0,show row 0.04 f a a = f a by simp [row]] at hG
  linarith only [hG]

end Wits.Gaussian.Local.Low
