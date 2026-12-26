/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracMixCost

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Table
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Charge Numbers
variable {u c s : ℝ} {p : Parameters}

set_option maxRecDepth 7000
variable {s N i j d r : ℕ}

def pref (s : ℕ) := 10^8*phiInt*s^3
def denominator (N : ℕ) := 10^14*25^3*unit*N
def mixNum (s j r : ℕ) :=
  ((pref s*mixedValue s j)*(100*64*64):ℕ) -
  denominator 512*10^8*(r+1)*j*j

def mixedRow (s r j : ℕ) := mixNum s j r / (100*64*64*denominator 512)
def mixedEntry (s r : ℕ) :=
  (Finset.Icc 1 128).sup' (by exact ⟨1,by simp⟩) (mixedRow s r)

theorem den_positive (hN : 0 < N) : 0 < denominator N := by
  have hh := unit_pos
  unfold denominator;positivity

theorem rational_identity (s N v : ℕ) :
    ((pref s*v:ℕ):ℝ)/(denominator N:ℝ) /10^8 = rational s N v := by
  unfold pref denominator rational gap rho amount
  push_cast;ring

theorem mix_arith (s j r : ℕ) :
    (mixedRow s r j:ℝ)/10^8 ≤ max 0
      (rational s 512 (mixedValue s j)-((j:ℝ)/64)^2*((r+1:ℝ)/100)) := by
  have hd : 0 < 100*64*64*denominator 512 :=
    Nat.mul_pos (by decide) (den_positive (by decide))
  by_cases h : denominator 512*10^8*(r+1)*j*j ≤ pref s*mixedValue s j*(100*64*64)
  · have hh := (Numbers.division (mixNum s j r) _ hd).1
    apply le_trans (div_le_div_of_nonneg_right hh (by norm_num : (0:ℝ) ≤ 10^8))
    apply le_max_of_le_right
    rw [← rational_identity,mixNum,Nat.cast_sub h]
    have hu : (0:ℝ) < denominator 512 := by exact_mod_cast den_positive (show 0 < 512 by decide)
    push_cast
    exact le_of_eq (by field_simp;ring)
  rw [mixedRow,mixNum,Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.zero_div,Nat.cast_zero,zero_div]
  exact le_max_left _ _

theorem right_safe (hs : 1 < s) (hS : s ≤ 200)
    (hg : |g-gap s| ≤ 0.04) (hc : Continuous h) (hD : 0 ≤ D)
    (hh : ∀ y, |h y| ≤ 2*|y|+D) (z : ℝ)
    (hr : ⌊100*R h (z+g)⌋ = (r:ℤ)) :
    (mixedEntry s r:ℝ)/10^8 ≤ rightPart h z := by
  have hn : 0 ≤ rightPart h z :=
    integral_nonneg (fun _ => mul_nonneg (ladder_pos _).1.le (sq_nonneg _))
  obtain ⟨j,hj,he⟩ := Finset.exists_mem_eq_sup'
    (show (Finset.Icc 1 128 : Finset ℕ).Nonempty from ⟨1,by simp⟩) (mixedRow s r)
  have hb := risk_cell hs hS hj hg hc hD hh z
  rw [bin,hr,Int.cast_natCast,show (r:ℝ)/100+0.01 = (r+1:ℝ)/100 by ring] at hb
  rw [mixedEntry,he]
  exact (mix_arith s j r).trans (max_le hn hb)

theorem left_safe (hs : 1 < s) (hS : s ≤ 200)
    (hg : |g-gap s| ≤ 0.04) (hc : Continuous h) (hD : 0 ≤ D)
    (hh : ∀ y, |h y| ≤ 2*|y|+D) (z : ℝ)
    (hr : ⌊100*R h (z-g)⌋ = (r:ℤ)) :
    (mixedEntry s r:ℝ)/10^8 ≤ leftPart h z := by
  have hu : |(-1:ℝ)|=1 := by norm_num
  obtain ⟨ha,hb,hv⟩ := turn_growth hc hD hh hu z
  rw [← opposite hc z]
  apply right_safe hs hS hg ha hb hv
  rw [zero_add,turn_risk hc hu,neg_one_mul,← sub_eq_add_neg]
  exact hr

end Wits.Gaussian.Local.Table
