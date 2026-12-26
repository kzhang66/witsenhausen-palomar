/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14RayObserver
public import WitsBenchmark.V14RayFinite

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
open Parameters Reference Central Outer Signal Packet Source Allocation
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t y : ℝ} {j : Bin} {n r k m : ℕ} {i : Bool}

def lowDen : ℕ := 10^21*500*100000
def highDen : ℕ := 10^21*100*100000^2

def charge (p : Row) (v k debit denom credit : ℕ) :=
  decide ((p k+debit)*denom ≤ 4*dist v (49400+25*k)^2*denom + credit)

def lowTest (i : Bool) (n : ℕ) :=
  charge (L i) (44490+n) (peak (L i) (44490+n) 40) 3725 lowDen (99992 * lowInt i n)
def highTest (i : Bool) (m n : ℕ) :=
  charge (H i m) (49500+n) (peak (H i m) (49500+n) 200) 6825 highDen
    (99987 * 99930 * highInt i m n)

def Checks := ∀ i,
  (∀ n, 81 ≤ n → n < 5011 → lowTest i n = true) ∧
  (∀ m ≤ 9, ∀ n < 5844, highTest i m n = true)

theorem demand (p : Row) (v k : ℕ) :
    request p v k = ((p k:ℝ)+625-4*(dist v (49400+25*k):ℝ)^2)/10^8 := by
  have hs := dist_sq v (49400+25*k)
  unfold request reading knot
  rw [show classical.k=(1:ℝ)/5 from rfl]
  push_cast at hs
  linarith only [hs]

theorem real_charge {p : Row} {v k debit denom credit : ℕ}
    (h : charge p v k debit denom credit = true) (hd : 0 < (denom:ℝ)) :
    request p v k + ((debit:ℝ)-625)/10^8 ≤ (credit:ℝ) / ((denom:ℝ)*10^8) := by
  unfold charge at h
  have he := Nat.cast_le (α:=ℝ) |>.mpr (of_decide_eq_true h)
  push_cast at he
  rw [demand,le_div_iff₀ (by positivity)]
  linarith only [he]

theorem bill_from_checks (h : Checks) (i : Bool) : Bills i := by
  constructor
  · intro n ha hb
    have hc := (h i).1 n ha hb
    unfold lowTest at hc
    have he := real_charge hc (by norm_num [lowDen])
    refine le_trans ?_ (cost_low i n)
    unfold lowDen at he
    push_cast at he
    linarith only [he]
  intro m hm n hn
  have hc := (h i).2 m hm n hn
  unfold highTest at hc
  have he := real_charge hc (by norm_num [highDen])
  refine le_trans ?_ (cost_high i m n)
  unfold highDen at he
  push_cast at he
  linarith only [he]

theorem finite_from_checks (h : Checks) : FiniteTests :=
  finite_of_knots fun i => knots_of_bills (bill_from_checks h i)

theorem exterior_from_checks (h : Checks) : FloorTests :=
  guarantee (finite_from_checks h)
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
