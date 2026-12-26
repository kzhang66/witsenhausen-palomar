/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14FineGateIntervals
public import WitsBenchmark.V14GeoArithmetic_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force
open Parameters Local Local.Low TableBound Real Trace Packet Central Saving.Near
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
variable {p : Parameters} {s i j k z : ℕ} {m L β ξ c a b : ℝ}

theorem tail_shift (hp : p.σ=5) (h : a ≤ b) :
    Real.exp ((b^2-a^2)/50) ≤ tail p a/tail p b := by
  have hv : StrictAnti (fun x : ℝ => Real.log (tail p x) + x^2/50) := by
    apply strictAnti_of_deriv_neg
    intro x
    have hx := (log_diff hp x).add (((hasDerivAt_id' x).pow 2).div_const 50)
    erw [hx.deriv]
    have hm : x/25 < hazard p x := by
      rw [hazard,lt_div_iff₀ (tpos p _)]
      linarith only [strict_revenue hp x]
    push_cast
    linarith only [hm]
  rw [← Real.le_log_iff_exp_le (div_pos (tpos p _) (tpos p _)),
    Real.log_div (tpos p _).ne' (tpos p _).ne']
  linarith only [hv.antitone h]

def width (s : ℕ) := if s < 60 then 76 else 100
def origin (s : ℕ) := 400 + 10*s
def level (s j : ℕ) :=
  ((origin s+j)^2-(origin s-width s)^2)/40000

theorem prior_level (s j : ℕ) :
    (level s j:ℝ)/2 ≤ ((centerLo s+node j)^2 - (centerLo s-(width s:ℝ)/40)^2)/50 := by
  have h₁ : width s ≤ origin s := by unfold width origin; split <;> omega
  have h₂ : (origin s-width s)^2 ≤ (origin s+j)^2 :=
    Nat.pow_le_pow_left (by omega) _
  have h := Nat.cast_le (α:=ℝ) |>.mpr (Nat.div_mul_le_self ((origin s+j)^2-(origin s-width s)^2) 40000)
  rw [Nat.cast_mul,Nat.cast_sub h₂,Nat.cast_pow,Nat.cast_pow,Nat.cast_sub h₁] at h
  unfold level centerLo node
  unfold origin at *
  push_cast at h
  linarith only [h]

theorem row_bounds (hc : RowCode s m L β ξ c) :
    (width s:ℝ)/40 ≤ m ∧ 0.125 ≤ β ∧ β ≤ 0.25 := by
  cases hc <;> unfold width <;> split_ifs <;> first | omega | norm_num

def trialM (z : ℕ) : ℝ := 1.648^z-1

theorem trialM_pos (hz : 0 < z) : 0 < trialM z :=
  sub_pos.mpr (one_lt_pow₀ (by norm_num) (Nat.ne_of_gt hz))

theorem mass (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hz : z ≤ level s j) :
    trialM z ≤ floorProb p s j m := by
  have he : (1.648:ℝ) ≤ Real.exp 0.5 := by
    have hh : Real.exp 1 = Real.exp 0.5 * Real.exp 0.5 := by
      rw [← Real.exp_add]; norm_num
    nlinarith only [hh,Real.exp_one_gt_d9,Real.exp_pos 0.5]
  have h := pow_le_pow_left₀ (by norm_num) he z
  rw [← Real.exp_nat_mul] at h
  have hz' : (z:ℝ) ≤ level s j := by exact_mod_cast hz
  have h₁ : (z:ℝ)*0.5 ≤ ((centerLo s+node j)^2 - (centerLo s-(width s:ℝ)/40)^2)/50 :=
    by linarith only [prior_level s j,hz']
  unfold trialM floorProb
  refine sub_le_sub (h.trans ((Real.exp_le_exp.mpr h₁).trans ?_)) le_rfl
  have hh : centerLo s - (width s:ℝ)/40 ≤ centerLo s + node j :=
    (sub_le_self _ (by positivity)).trans (le_add_of_nonneg_right (by unfold node;positivity))
  exact (tail_shift hp hh).trans (div_le_div_of_nonneg_right
    (tail_antitone p (sub_le_sub_left (row_bounds hc).1 _)) (tpos p _).le)

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force
