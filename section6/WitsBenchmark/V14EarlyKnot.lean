/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14EarlyTier

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Early
open Parameters Local Local.Low TableBound Trace Packet Central Saving
set_option maxHeartbeats 6400000
set_option maxRecDepth 26000
set_option Elab.async false
variable {d k i j : ℕ} {b : Band} {x : ℝ}

def top (b : Band) (x : ℝ) :=
  0.0008*x+quad b*x^2+slack b+0.04*rightPiece 8.05 x

theorem product (hb : Paid b) (x y : ℝ) :
    0.08*x*y ≤ quad b*x^2 + coef b*y^2 := by
  have hp := Nat.cast_le (α:=ℝ) |>.mpr hb.2.1
  push_cast at hp
  have hq : 0 < b.Q := by
    by_contra! hx
    have he := hb.2.1
    rw [show b.Q=0 by omega,mul_zero] at he
    omega
  have hqp : 0 < quad b := by unfold quad;positivity
  have hcp : 0.0016 ≤ coef b * quad b := by
    unfold coef quad
    linarith only [hp]
  apply le_of_mul_le_mul_right _ hqp
  linarith only [mul_le_mul_of_nonneg_right hcp (sq_nonneg y),sq_nonneg (quad b*x-0.04*y)]

theorem tax_bound (b : Band) (j : ℕ) :
    coef b*(step j)^2 ≤ (costs b j:ℝ)/10^9 + slack b := by
  have hn : b.P*j*j ≤ tax b j+b.B := by unfold tax;omega
  have ht := Nat.cast_le (α:=ℝ) |>.mpr hn
  unfold coef costs slack step
  push_cast at ht ⊢
  linarith only [ht]

theorem score_bound (hb : Paid b) (i j : ℕ) :
    (Saving.score (costs b) i j : ℝ)/10^9 ≤ top b (Saving.knot i) := by
  have he : step (j+1) = step j+0.01 := by unfold step;push_cast;ring
  rw [scale_score,he,top]
  linarith only [tax_bound b j, product hb (Saving.knot i) (step j),
    show 0 ≤ rightPiece 8.05 (Saving.knot i) from sq_nonneg _]

theorem far_bound (hb : Paid b) (hd : b.L ≤ d) (hd' : 2 ≤ d) (hk : k < b.K) (hx : 0 ≤ x) :
    Saving.far (((k:ℝ)+1)/100) ((d:ℝ)/40) x ≤ top b x := by
  have hl := long hb hd hk (by decide : 194 ≤ 800) le_rfl
  have ht := tax_bound b 800
  have hp := product hb x (step 800)
  rw [show step 800 = 8 by norm_num [step]] at hl ht hp
  have hq : 8.05 ≤ (d:ℝ)/40+8 := by
    have hh : (2:ℝ) ≤ d := by exact_mod_cast hd'
    linarith only [hh]
  have hh : rightPiece ((d:ℝ)/40+8) x ≤ rightPiece 8.05 x := by
    unfold rightPiece
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max (sub_le_sub_left hq _) le_rfl) 2
  unfold price at hl
  unfold Saving.far top
  rcases le_total x ((d:ℝ)/40+8) with h|h
  · rw [max_eq_left (sub_nonneg.mpr h)]
    linarith only [hl,ht,hp,hx,show 0 ≤ rightPiece 8.05 x from sq_nonneg _]
  rw [max_eq_right (sub_nonpos.mpr h)]
  rw [rightPiece,max_eq_left (sub_nonneg.mpr h)] at hh
  linarith only [hl,ht,hp,hx,hh]

theorem knot_bound (hb : Paid b) (hd : b.L ≤ d) (hd' : 2 ≤ d) (hk : k < b.K)
    (next : Bool) (i : ℕ) :
    savedCeil next (((k:ℝ)+1)/100) ((d:ℝ)/40) (costs b) i ≤ top b (Saving.knot i) := by
  have hx : 0 ≤ Saving.knot i := by unfold Saving.knot;positivity
  have hh : (winningScore (costs b) i:ℝ)/10^9 ≤ top b (Saving.knot i) := by
    rw [winningScore,Int.cast_max,Int.cast_zero,←max_div_div_right (by positivity),zero_div]
    exact max_le (by unfold top quad slack rightPiece;positivity) (score_bound hb i _)
  have he := max_le hh (far_bound hb hd hd' hk hx)
  unfold savedCeil
  dsimp only
  split
  · exact (min_le_left _ _).trans he
  exact he

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Early
