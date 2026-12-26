/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PracTableRebate

@[expose] public section

/-! ### PracRationalFactor -/
section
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

set_option maxRecDepth 7500
variable {s N i : ℕ}

def numLeft (s N : ℕ) := 1875*(s+1)*N^2
def numRight (s N i : ℕ) := (s+1)^2*top N i^2*(s-1)
def minusTerm (s N : ℕ) := 1875*N^2*(s-1)
def divisor (s N : ℕ) := 25*(s-1)*(s+1)*N^2
def numerator (s N i : ℕ) := max (numLeft s N) (numRight s N i - minusTerm s N)
def fullDen (s N : ℕ) := 5000*(divisor s N)^2
def intFactor (s N i : ℕ) :=
  unit*(fullDen s N-(numerator s N i)^2)/fullDen s N

theorem denom_nonzero (hs : 1 < s) (hN : 0 < N) : 0 < divisor s N := by
  have hv : 0 < s-1 := by omega
  unfold divisor;positivity

theorem numerator_cast (s N i : ℕ) :
    (numerator s N i:ℝ) = max (numLeft s N:ℝ) ((numRight s N i:ℝ) - minusTerm s N) := by
  unfold numerator
  rcases le_total (minusTerm s N) (numRight s N i) with h|h
  · rw [Nat.cast_max,Nat.cast_sub h]
  have hu := sub_nonpos.mpr (show (numRight s N i:ℝ) ≤ minusTerm s N by exact_mod_cast h)
  rw [Nat.sub_eq_zero_of_le h,max_eq_left (Nat.zero_le _),
    max_eq_left (hu.trans (Nat.cast_nonneg _))]

theorem cutoff_cast (hs : 1 < s) (hi : i < N) :
    cutoff s N i = (numerator s N i:ℝ)/(divisor s N:ℝ) := by
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hp : (0:ℝ) < ↑(s-1:ℕ) := by exact_mod_cast (show 0 < s-1 by omega)
  have hd : (0:ℝ) < divisor s N := by exact_mod_cast denom_nonzero hs (by omega : 0 < N)
  rw [cutoff,top_real hi,numerator_cast,← max_div_div_right hd.le]
  congr 1
  · unfold gap numLeft divisor
    push_cast [Nat.cast_sub (show 1 ≤ s by omega)] at hp ⊢
    field_simp;ring
  unfold gap numRight minusTerm divisor
  push_cast [Nat.cast_sub (show 1 ≤ s by omega)] at hp ⊢
  field_simp;ring

end Wits.Gaussian.Local.Table
end
end

/-! ### PracTableGG -/
section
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

set_option maxRecDepth 6000
variable {s N i j : ℕ}

def ratio (j : ℕ) := ((j:ℝ)/256)^2
def sample (s N i j : ℕ) :=
  rho*gap s^3*amount (cellPay false s 256 j N i (factorG s N i))/N
def gridInt (s j : ℕ) :=
  pref s*value false s 256 j 4200 (factorG s 4200) / denominator 4200

theorem grid_floor (s j : ℕ) :
    (gridInt s j:ℝ)/10^8 ≤ ∑ i ∈ Finset.range 4200, sample s 4200 i j := by
  rw [gridInt]
  have hh := (Numbers.division (pref s*value false s 256 j 4200 (factorG s 4200)) _
    (den_positive (show 0 < 4200 by decide))).1
  apply le_trans (div_le_div_of_nonneg_right hh (by norm_num : (0:ℝ) ≤ 10^8))
  rw [rational_identity,total_exact]
  exact le_rfl

theorem sample_lower (hs : 88 ≤ s) (hS : s ≤ 200) (hi : i < N) (j : ℕ) :
    sample s N i j ≤ rebate (cutoff s N i) *
      tab (gap s) (massW s N i) (ratio j*massW s N (N-1-i)) (point N i) (point N (i+1)) := by
  rcases Nat.eq_zero_or_pos j with h|h
  · subst j
    simp only [sample,cellPay,cell,mul_zero,Nat.zero_div,amount,Nat.cast_zero,
      zero_div,ratio,zero_pow (by decide : 2≠0),zero_mul,tab,if_pos]
    norm_num
  have hh := cell_bound hS hi (show 0 < 256 by decide) h false _ (cutoff_floor hs hS hi)
  have hh' := massW_pos s N (N-1-i)
  have hp : 0 < ratio j*massW s N (N-1-i) := by unfold ratio;positivity
  rw [tab,if_neg hp.ne']
  simpa only [Nat.cast_ofNat,weightB,Bool.false_eq_true,if_false,sample,ratio] using hh

def line (s j : ℕ) (w k : ℝ) (i : ℕ) :=
  k*((1-w)*sample s 4200 i j+w*sample s 4200 i (j+1))

theorem line_sum (hw : w ∈ Icc (0:ℝ) 1) (hk : 0 ≤ k) (s j : ℕ) :
    k*((1-w)*((gridInt s j:ℝ)/10^8)+w*((gridInt s (j+1):ℝ)/10^8)) ≤
       ∑ i ∈ Finset.range 4200, line s j w k i := by
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (grid_floor s j) (sub_nonneg.mpr hw.2))
    (mul_le_mul_of_nonneg_left (grid_floor s (j+1)) hw.1)) hk) (le_of_eq ?_)
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
  rfl

end Wits.Gaussian.Local.Table
end
end
