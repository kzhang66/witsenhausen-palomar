/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleRawRatio

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

open Raw
def recover (D : ℤ) (z : ℤ) : ℝ := (z:ℝ)/D
def decodeCell (D : ℤ) (c : Raw.Cell) : Piece := (recover D c.1,recover D c.2.1,c.2.2.map (recover D))
def trig (x : ℝ) (k : ℕ) := Real.cos ((k:ℝ)*Real.arccos x)

variable {b c d D X : ℤ}

theorem trig_step (hx : x ∈ Icc (-1:ℝ) 1) (n : ℕ) :
    2*x * trig x (n+1) - trig x n = trig x (n+2) := by
  have hh := cos_rec (Real.arccos x) n
  rw [Real.cos_arccos hx.1 hx.2] at hh
  exact hh

theorem column_poly (hx : x ∈ Icc (-1:ℝ) 1) (hz : (X:ℝ)=(base:ℝ)*x) (hd : 0 < D)
    (as : List ℤ) (n : ℕ)
    (hb : (b:ℝ)=(base:ℝ)^n*trig x n)
    (hc : (c:ℝ)=(base:ℝ)^(n+1)*trig x (n+1)) :
    (polyI X as b c:ℝ) = (D:ℝ)*(base:ℝ)^(n+as.length)*cheb n (as.map (recover D)) x := by
  induction as generalizing n b c with
  | nil => simp [polyI,cheb]
  | cons u us ih =>
    have hh : ((2*X*c-base^2*b:ℤ):ℝ)=(base:ℝ)^(n+1+1)*trig x (n+1+1) := by
      push_cast
      rw [hb,hc,hz,← trig_step hx n,pow_succ,pow_succ]
      ring
    rw [polyI,Int.cast_add,ih (n+1) hc hh,List.map_cons,cheb,List.length_cons]
    have hD : (D:ℝ) ≠ 0 := (Int.cast_pos.mpr hd).ne'
    push_cast
    rw [hb,show n+(us.length+1)=n+1+us.length by omega]
    unfold recover trig
    rw [pow_add (base:ℝ) (n+1),pow_succ,pow_succ]
    field_simp

end Wits.Gaussian.Reference.Rule
