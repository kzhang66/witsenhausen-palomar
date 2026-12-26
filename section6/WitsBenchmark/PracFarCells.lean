/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracFarCorner_M
public import WitsBenchmark.PracFarAll
public import WitsBenchmark.PracFarOutside

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Far
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Numbers Parameters
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

variable {h : ℝ → ℝ}

theorem bend_row (hs : limits h a) (hi : i < 36)
    (hd : d ∈ Icc (knot i) (knot (i+1))) (n : ℕ) (hn : n < 320) :
    GoodCell (fun z => 4+bend z (h (a+d+z)-(a+d))) (bendCell i)
      ((scale:ℝ)*10^9) n := by
  have hg := (pass_bend hi).2 n hn
  refine ⟨(gain i n:ℝ)/(scale:ℝ),div_nonneg (by exact_mod_cast hg) (by norm_num [scale]),
    fun z hz => curve_interior hs hi hd hz,?_⟩
  rw [bendCell,max_eq_right hg,Int.cast_mul,Int.ofNat_eq_natCast,Int.cast_natCast]
  exact le_of_eq (by rw [div_mul_div_comm])

theorem risk_row (hs : limits h a) (hd : d ∈ Icc (knot i) (knot (i+1))) (n : ℕ) :
    GoodCell (fun z => (a+d-h (a+d+z))^2) (riskCell i) (10^17) n := by
  by_cases hu : i+n+2 ≤ 300
  · let w := max 0 (Int.ofNat (250*i) - Int.ofNat (ceilH ((i+n+2)-160)))
    refine ⟨((w:ℝ)/10000)^2,sq_nonneg _,?_,?_⟩
    · intro z hz
      unfold w
      rw [Int.cast_max,Int.cast_zero,Int.cast_sub,Int.ofNat_eq_natCast,Int.ofNat_eq_natCast,
        Int.cast_natCast,Int.cast_natCast,Nat.cast_mul,Nat.cast_ofNat]
      rcases le_total ((250:ℝ)*i - ceilH (i+n+2-160)) 0 with hw|hw
      · rw [max_eq_left hw,zero_div]
        simpa only [zero_pow (by decide : (2:ℕ)≠0)] using sq_nonneg (a+d-h (a+d+z))
      rw [max_eq_right hw]
      have hin := top_bound hs hd hz hu
      rw [← add_assoc a d z] at hin
      have hl := hd.1
      unfold knot at hl
      exact pow_le_pow_left₀ (by positivity) (by linarith only [hl,hin]) 2
    rw [riskCell,if_pos hu]
    change ((w^2*Int.ofNat (weight n):ℤ):ℝ)/_ ≤ _
    rw [Int.cast_mul,Int.cast_pow,Int.ofNat_eq_natCast,Int.cast_natCast]
    exact le_of_eq (by ring)
  refine ⟨0,le_rfl,fun _ _ => sq_nonneg _,?_⟩
  rw [riskCell,if_neg hu,Int.cast_zero,zero_div,zero_mul]

theorem grid_covered {i n : ℕ} (hd : d ∈ Icc (knot i) (knot (i+n+1))) :
    ∃ j, i ≤ j ∧ j < i+n+1 ∧ d ∈ Icc (knot j) (knot (j+1)) := by
  induction n with
  | zero => exact ⟨i,le_rfl,by omega,hd⟩
  | succ n ih =>
    rcases le_total d (knot (i+n+1)) with hu|hu
    · obtain ⟨j,hg,hk,hc⟩ := ih ⟨hd.1,hu⟩
      exact ⟨j,hg,by omega,hc⟩
    exact ⟨i+n+1,by omega,by omega,hu,hd.2⟩

end Wits.Gaussian.Local.Low.Far
