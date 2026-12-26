/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PracRuleCell

@[expose] public section

/-! ### PracRuleCells0 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

theorem valid_ref0 : ValidCell pc0 := by
  norm_num [ValidCell,center,half,boundedCoeffs,pc0,size,coeffMass,abs_div]

theorem valid_ref1 : ValidCell pc1 := by
  norm_num [ValidCell,center,half,boundedCoeffs,pc1,size,coeffMass,abs_div]

theorem valid_ref2 : ValidCell pc2 := by
  norm_num [ValidCell,center,half,boundedCoeffs,pc2,size,coeffMass,abs_div]

end Wits.Gaussian.Reference.Rule
end
end

/-! ### PracRuleCells3 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

theorem valid_ref3 : ValidCell pc3 := by
  norm_num [ValidCell,center,half,boundedCoeffs,pc3,size,coeffMass,abs_div]

theorem valid_ref4 : ValidCell pc4 := by
  norm_num [ValidCell,center,half,boundedCoeffs,pc4,size,coeffMass,abs_div]

theorem valid_ref5 : ValidCell pc5 := by
  norm_num [ValidCell,center,half,boundedCoeffs,pc5,size,coeffMass,abs_div]

end Wits.Gaussian.Reference.Rule
end
end

/-! ### PracRuleCells6 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

theorem valid_ref6 : ValidCell pc6 := by
  norm_num [ValidCell,center,half,boundedCoeffs,pc6,size,coeffMass,abs_div]

theorem valid_ref7 : ValidCell pc7 := by
  norm_num [ValidCell,center,half,boundedCoeffs,pc7,size,coeffMass,abs_div]

theorem valid_ref8 : ValidCell pc8 := by
  norm_num [ValidCell,center,half,boundedCoeffs,pc8,size,coeffMass,abs_div]

end Wits.Gaussian.Reference.Rule
end
end

/-! ### PracRuleReal -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

open Central Local.Numbers

def atom (c : Piece) (f : ℝ → ℝ) (t : ℝ) :=
  (half c*dens classical (position c t)) * row 0.04 (R f) (position c t) (signal c t)

def physical (c : Piece) (f : ℝ → ℝ) (x : ℝ) :=
  dens classical x * row 0.04 (R f) x (branch c x)

def estimate (c : Piece) (f : ℝ → ℝ) := quadrature (atom c f)
def priceCell (c : Piece) (f : ℝ → ℝ) :=
  ∫ x in c.1..c.2.1, physical c f x

variable {c : Piece}

theorem source_real (x : ℝ) : sourceC x=(dens classical x:ℂ) := by
  rw [sourceC,source_density (p:=classical) (by rfl),neg_div,Complex.exp_neg,div_eq_mul_inv (_/5)]
  push_cast
  rfl

theorem channel_real (hm : Measurable f) (x u : ℝ) :
    channelC f x u = (row 0.04 (R f) x u:ℂ) := by
  rw [channelC,row,risk_on_real hm]
  push_cast
  norm_num

theorem real_cost (hm : Measurable f) (c : Piece) (hx : x ∈ Icc (-1:ℝ) 1) :
    realSlice (integrand c f) x = atom c f x := by
  have he : stretch c x=(position c x:ℂ) := by
    unfold stretch position
    push_cast
    rfl
  rw [realSlice,integrand,he,poly_real hx,channel_real hm,source_real,atom,signal,
    ← Complex.ofReal_mul,← Complex.ofReal_mul,Complex.ofReal_re]

theorem nodewise {xs : List Node} (hs : ∀ c ∈ xs, c ∈ nodes)
    (he : ∀ x ∈ Icc (-1:ℝ) 1, f x=g x) : applyTo xs f = applyTo xs g := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    rw [applyTo,applyTo,ih (fun d hd => hs d (List.mem_cons_of_mem _ hd)),
        he _ (abs_le.mp (proper (hs c List.mem_cons_self)).1.le)]

theorem signal_at (hc : ValidCell c) (t : ℝ) :
    branch c (position c t) = signal c t := by
  have hp : c.2.1-c.1 ≠ 0 := by
    have h := hc.2.1
    unfold half at h
    linarith
  unfold branch signal position center half
  congr 1
  field_simp
  ring

theorem cell_integral (hc : ValidCell c) :
    (∫ t in (-1:ℝ)..1, atom c f t) = priceCell c f := by
  have hp : 0 < half c := by linarith only [hc.2.1]
  have he : atom c f = fun t => half c * physical c f (center c + half c*t) := by
    funext t
    change _ = half c*physical c f (position c t)
    rw [atom,physical,signal_at hc,mul_assoc]
  rw [he,intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_add_mul _ hp.ne',
    smul_eq_mul,mul_inv_cancel_left₀ hp.ne',
    show center c+half c*(-1)=c.1 by unfold center half;ring,
    show center c+half c*1=c.2.1 by unfold center half;ring]
  rfl

theorem rule_physical (hc : ValidCell c) (hm : Measurable f) (hf : ∀ t, |f t| ≤ 65) :
    |estimate c f - priceCell c f| ≤ error (4*10^9) := by
  rw [estimate,← cell_integral hc]
  have he : ∀ x ∈ Icc (-1:ℝ) 1, realSlice (integrand c f) x=atom c f x :=
    fun _ hx => real_cost hm _ hx
  have h := rule_cell hc hm hf
  rw [quadrature,nodewise (fun _ hd => hd) he,
    intervalIntegral.integral_congr (by rw [uIcc_of_le (by norm_num : (-1:ℝ)≤1)];exact he)] at h
  exact h

end Wits.Gaussian.Reference.Rule
end
end
