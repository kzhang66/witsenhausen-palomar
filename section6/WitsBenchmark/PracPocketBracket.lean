/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracPocketValues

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

theorem L_nonnegative (s : Side) (hw : 0 ≤ w) (hz : 0 ≤ z) : 0 ≤ L s w z := by
  have h := s.mass
  have hh : 0 < s.dist := by linarith only [s.far]
  unfold L;positivity

theorem N_nonnegative (s : Side) (hw : 0 ≤ w) (z : ℝ) : 0 ≤ N s w z := by
  have h := s.mass
  have hh : 0 < s.dist := by linarith only [s.far]
  unfold N;positivity

theorem top_L (hf : Fits f s w) (hw : 0 ≤ w)
    (hz : 0 ≤ z) (hz' : z ≤ mm q) :
    L s w z ≤ val (ceilingL f q) := by
  have hc : L s w z ≤ val ((2*q+6000)*1000000) := by
    apply (min_le_left _ _).trans
    unfold val;push_cast
    unfold mm at hz'
    linarith only [hz']
  unfold ceilingL;dsimp only
  split
  · exact hc
  next h =>
    have h1 := round_upper (m₀:=(max f.gap (q+1000)+2*f.rad)*f.mult) (d₀:=1000000)
      (q:=nearArg f q) (by norm_num) (by
        have ha : (nearArg f q:ℝ) ≤ 60000000000 := by exact_mod_cast le_of_not_gt h
        unfold Rise.point;linarith only [ha])
    rw [L_factor,near_id,hf.width,hf.gap,hf.ratio] at h1
    have hp : 0 < s.dist := by linarith only [s.far]
    have hm := s.mass
    have h2 := pow_le_pow_left₀ (by positivity : 0 ≤ z+2*w) (add_le_add hz' (le_refl (2*w))) 2
    have h3 := pow_le_pow_left₀ (le_max_right (s.dist-mm q) 0)
      (max_le_max (sub_le_sub_left hz' _) le_rfl) 2
    unfold val
    rw [Int.cast_min,← min_div_div_right (by norm_num)]
    refine le_min hc (le_trans (min_le_right _ _) (le_trans ?_ h1))
    refine mul_le_mul ?_ (Real.exp_le_exp.mpr (by linarith only [h2,h3])) (Real.exp_pos _).le ?_
    · apply mul_le_mul_of_nonneg_right _ hm
      exact add_le_add (max_le_max le_rfl (add_le_add hz' le_rfl)) le_rfl
    positivity

theorem top_N (hf : Fits f s w) (hw : 0 ≤ w) (hc : w ≤ 0.52)
    (hh : 0 ≤ mm h) (hz : mm h ≤ z) (hz' : z ≤ mm q) (hq : mm q ≤ 1) :
    N s w z ≤ val (ceilingN f h q) := by
  have hp : 0 < s.dist := by linarith only [s.far]
  have hm := s.mass
  have hz0 := hh.trans hz
  have h1 : Rise.point (awayArg f h q) ≤ 12 := by
    rw [away_id,hf.width,hf.gap]
    have hh' := hz0.trans hz'
    have he := pow_le_pow_left₀ (by positivity : 0 ≤ mm q+2*w)
      (by linarith only [hq,hc] : mm q+2*w ≤ 3) 2
    linarith only [he,sq_nonneg (s.dist+mm h)]
  have hb := round_upper (m₀:=(f.gap+2*f.rad)*f.mult) (d₀:=1000000) (by norm_num) h1
  rw [N_factor,away_id,hf.width,hf.gap,hf.ratio] at hb
  have h2 := pow_le_pow_left₀ (by positivity : 0 ≤ z+2*w) (add_le_add hz' (le_refl (2*w))) 2
  have h3 := pow_le_pow_left₀ (by positivity : 0 ≤ s.dist+mm h) (add_le_add le_rfl hz) 2
  exact le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by linarith only [h2,h3] : ((z+2*w)^2-(s.dist+z)^2)/2 ≤ ((mm q+2*w)^2-(s.dist+mm h)^2)/2))
    (by positivity : 0 ≤ (s.dist+2*w)*s.ratio)) hb

theorem top_bell (hh : 0 ≤ mm h) (hz : mm h ≤ z) :
    bell z ≤ val (roundTop 39895 100000 (-2500*h^2)) := by
  have hh' : Rise.point (-2500*h^2) = -(mm h^2/2) := by unfold mm Rise.point;push_cast;ring
  have he := round_upper (m₀:=39895) (d₀:=100000) (q:=-2500*h^2)
    (by norm_num) (by rw [hh'];linarith only [sq_nonneg (mm h)])
  rw [hh',Int.cast_ofNat,Int.cast_ofNat] at he
  rw [bell_eq,Quad.shape]
  exact le_trans (mul_le_mul (show unitFactor ≤ 39895/100000 by linarith only [factor_both.2])
    (Real.exp_le_exp.mpr (show -(z^2/2) ≤ -(mm h^2/2) by linarith only [pow_le_pow_left₀ hh hz 2])) (Real.exp_pos _).le
    (by norm_num)) he

end Wits.Gaussian.Local.Scatter.Narrow
