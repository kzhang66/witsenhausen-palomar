/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14CP53Boxes

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Affine
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near GateCount
open Calc (pt)
open Calc.BackRoof (endpoint signal signal_eq endpoint_eq)
set_option maxHeartbeats 36000000
set_option maxRecDepth 62000
set_option Elab.async false
variable {p : Parameters} {s b i j k r t z l u x h f n a m N d e K : ℕ}
variable {y w L β c ξ M v : ℝ}

open Wits.Gaussian.V14.Outer.Gap
variable {A B H : ℕ}
def extra (h : ℕ) := if h < 120 then 10 else 0

def Ticket (a x b l u h z n K H d m e : ℕ) : Prop :=
  width b < origin a ∧ 0 < z ∧ 0 < n ∧ 0 < m ∧ d^2 ≤ 625*(400*K+(l-h)^2) ∧
  Numeric.Certified (25*(origin a-width b)) (25*(origin a+x)) z ∧
  (8*n*m*e+2000*(m+(m-n*(m-1))*H))*Outer.Gap.unit ≤
    5*((n*(m-1)*(l-h)^2+400*(n*(m-1)-m)*K)*Outer.Gap.unit+
        m*(5*l-(h+1)+extra h)^2*sumFee (n*z) b l u)

instance (a x b l u h z n K H d m e : ℕ) : Decidable (Ticket a x b l u h z n K H d m e) := by
  unfold Ticket
  infer_instance

theorem credit (hm : 0 < m) (hl : K ≤ k) (hh : k ≤ H) :
    (m:ℝ)*k + ((n*(m-1)-m:ℕ):ℝ)*K ≤
      (n:ℝ)*(m-1)*k + ((m-n*(m-1):ℕ):ℝ)*H := by
  rcases le_total (n*(m-1)) m with ht|ht
  · have h₁ := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hh)
      (Nat.cast_nonneg (m-n*(m-1) : ℕ))
    rw [Nat.sub_eq_zero_of_le ht,Nat.cast_zero,Nat.cast_sub ht,Nat.cast_mul,
      Nat.cast_sub hm,Nat.cast_one]
    rw [Nat.cast_sub ht,Nat.cast_mul,Nat.cast_sub hm,Nat.cast_one] at h₁
    linarith only [h₁]
  · have h₁ := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hl)
      (Nat.cast_nonneg (n*(m-1)-m : ℕ))
    rw [Nat.sub_eq_zero_of_le ht,Nat.cast_zero,Nat.cast_sub ht,Nat.cast_mul,
      Nat.cast_sub hm,Nat.cast_one]
    rw [Nat.cast_sub ht,Nat.cast_mul,Nat.cast_sub hm,Nat.cast_one] at h₁
    linarith only [h₁]

theorem height (hk : K ≤ k) (hd : d^2 ≤ 625*(400*K+(l-h)^2))
    (hi : l ≤ i) (hh : j ≤ h) :
    0.04*(pt d)^2 ≤ minPrice i j k ∧
    (k:ℝ)/100 + 0.04*(((l-h:ℕ):ℝ)/40)^2 ≤ minPrice i j k := by
  have h₁ : ((l-h:ℕ):ℝ)/40 ≤ max (max (floorD i j) (-floorD i j-0.025)) 0 := by
    exact le_trans (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (show l-h ≤ base i j by unfold base;omega)) (by norm_num)) (distance i j)
  have h₂ : 0.04*(((l-h:ℕ):ℝ)/40)^2 ≤ minEffort i j :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ 2) (by norm_num)
  have h₃ : (k:ℝ)/100 + 0.04*(((l-h:ℕ):ℝ)/40)^2 ≤ minPrice i j k :=
    (add_le_add le_rfl h₂).trans (le_max_right _ _)
  refine ⟨le_trans ?_ h₃,h₃⟩
  have he := Nat.cast_le (α:=ℝ) |>.mpr hd
  push_cast at he
  unfold pt
  linarith only [he, Nat.cast_le (α:=ℝ) |>.mpr hk]

private theorem real_price {U C E D G n m q h : ℝ} (hu : 0 < U)
    (h₀ : (8*n*m*E+2000*(m+h))*U ≤ 5*((n*(m-1)*D^2+400*q)*U+m*G^2*C)) :
    n*m*(E/1000)+0.25*(m+h) ≤
      25*(n*(m-1)*0.04*(D/40)^2 + q/100 + m*(G/200)^2*(C/U)) := by
  field_simp
  linarith only [h₀]

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Affine

