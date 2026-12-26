/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracQuotientInput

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

set_option maxRecDepth 5000
variable {s N i j d : ℕ}

def denB (whole : Bool) (s N i : ℕ) :=
  if whole then unweighted s N (N-1-i) else charged s N (N-1-i)
def weightB (whole : Bool) (s N i : ℕ) :=
  if whole then (1:ℝ) else massW s N (N-1-i)

theorem weightB_pos (whole : Bool) (s N i : ℕ) : 0 < weightB whole s N i := by
  cases whole
  · exact massW_pos _ _ _
  exact one_pos

theorem denB_le (hs : s ≤ 200) (hi : i < N) (whole : Bool) :
    av (gap s) (weightB whole s N i) (1-point N i) (1-point N (i+1)) ≤ amount (denB whole s N i) := by
  rw [← reversed hi]
  cases whole <;> simp only [weightB,denB,Bool.false_eq_true,if_false,if_true]
  · exact charged_le hs (by omega : N-1-i < N)
  exact unweighted_le hs (by omega : N-1-i < N)

def cellPay (whole : Bool) (s d j N i f : ℕ) :=
  cell (charged s N i) (denB whole s N i) d j f

theorem cell_bound (hs : s ≤ 200) (hi : i < N) (hd : 0 < d) (hj : 0 < j)
    (whole : Bool) (f : ℕ) (hf : amount f ≤ e) :
    rho*gap s^3*amount (cellPay whole s d j N i f)/N ≤
      e*ordinate (gap s) (massW s N i) (((j:ℝ)/d)^2*weightB whole s N i)
        (point N i) (point N (i+1)) := by
  have ht := term_safe (massW_pos _ _ _) (weightB_pos _ _ _ _) hd hj
    (by unfold gap;positivity : 0 ≤ gap s) (cell_bounds hi).2.1.le f hf
    (charged_le hs hi) (denB_le hs hi whole)
  exact le_trans (le_of_eq (by unfold cellPay point;push_cast;ring)) ht

def top (N i : ℕ) := max (i+1) (N-i)
def exponentN (s N i : ℕ) := (2*s+1)*top N i*top N i
def exponentD (N : ℕ) := 1250*N*N
def factorM (s N i : ℕ) :=
  min (unit*(s-1)^3/s^3)
    (unit*unit*(s+1)^3/(expUpper (exponentN s N i) (exponentD N)*s^3))

theorem top_limit (hi : i < N) : top N i ≤ N := max_le hi (Nat.sub_le _ _)

theorem top_real (hi : i < N) : distanceCap (point N i) (point N (i+1)) =
    ((top N i:ℝ)/N)^2 := by
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [distanceCap,point,point,show 1-(i:ℝ)/N = (↑(N-i):ℝ)/N by
    rw [Nat.cast_sub hi.le];field_simp]
  unfold top
  rcases le_total (i+1) (N-i) with h|h
  · rw [max_eq_right h,max_eq_right (div_le_div_of_nonneg_right
      (show (↑(i+1):ℝ) ≤ ↑(N-i) by exact_mod_cast h) hp.le)]
  rw [max_eq_left h,max_eq_left (div_le_div_of_nonneg_right
    (show (↑(N-i):ℝ) ≤ ↑(i+1) by exact_mod_cast h) hp.le)]

theorem touched (hi : i < N) (s : ℕ) :
    dc (gap (s+1)) (gap s) (distanceCap (point N i) (point N (i+1))) =
    (exponentN s N i:ℝ)/(exponentD N:ℝ) := by
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [dc,top_real hi,exponentN,exponentD,gap,gap]
  push_cast;field_simp;ring

end Wits.Gaussian.Local.Table
