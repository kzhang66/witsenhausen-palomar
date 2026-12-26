/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PracHorner

@[expose] public section

/-! ### PracFarGrid -/
section
namespace Wits.Gaussian.Local.Low.Far
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800

open Numbers

def floorH (n : Nat) : Nat :=
  let a := 12800^64
  let b := (12800+21*n)^64
  4601+420000*a/(10*a+13*b)

def ceilH (n : Nat) : Nat :=
  let k := (200-n)^2
  let e := expUpper (n*n) 3200
  let f := expUpper (115*n+1058) 10000
  1+((8000*10000000*unit+71*(25*n+607)*e*k)*f*1000)/(k*10000000*unit^2)

def density (n : Nat) : Nat := 9973500*unit/expUpper (n*n) 3200

def edge (j : Nat) : Int := Int.ofNat j-160
def gap (j : Nat) := min (edge j).natAbs (edge (j+1)).natAbs
def weight (j : Nat) := density (max (edge j).natAbs (edge (j+1)).natAbs)

def bottom (i j : Nat) : Int :=
  -Int.ofNat (floorH (min 58 ((i+j)-102)))-Int.ofNat (250*(i+1))
def top (i j : Nat) : Int := Int.ofNat (ceilH ((i+j+2)-160))-Int.ofNat (250*i)
def coeff (j : Nat) : Int := Int.ofNat (gap j ^ 2)-1600
def vertex (i j : Nat) : Int :=
  max (bottom i j) (min (top i j) ((400000*(edge j + edge (j+1))) / coeff j))

def scale : Int := 320000000000
def val (A p v w : Int) :=
  5*scale + (if 0 ≤ A then A*p*(2*v-p) else A*v^2) - 1600000*w*v

def raw (i j : Nat) :=
  let F := val (coeff j) (vertex i j)
  let l := bottom i j
  let u := top i j
  let z := edge j
  let w := edge (j+1)
  min (min (F l z) (F l w)) (min (F u z) (F u w))

def gain (i j : Nat) : Int :=
  if (i+j < 102 ∨ 300 < i+j+2) then
    if 80 ≤ gap j then 233*3200000000 else 118*3200000000
  else raw i j

def bendCell (i j : Nat) : Int := max 0 (gain i j) * Int.ofNat (weight j)
def riskCell (i j : Nat) : Int :=
  if i+j+2 ≤ 300 then
    (max 0 (Int.ofNat (250*i) - Int.ofNat (ceilH ((i+j+2)-160))))^2 * Int.ofNat (weight j)
  else 0

def riskTarget (i : Nat) : Int :=
  22000000000000000 + 2500000000000*Int.ofNat (i+1)*(460-Int.ofNat (i+1))

def tabSum (f : Nat → Int) (k : Nat) : Int := ((List.range k).map f).sum
def bendPass (i : Nat) := decide (4031600000*scale < tabSum (bendCell i) 320)
def riskPass (i : Nat) := decide (riskTarget i < tabSum (riskCell i) 320)

end Wits.Gaussian.Local.Low.Far
end

/-! ### PracSourceInt -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Numbers
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Sites Central
variable {u c s : ℝ} {p : Parameters}

def phiInt : ℕ := 39894228040143
def rho : ℝ := phiInt/10^14
def polyN (j : ℕ) := 228880615234375+78124*j^2
def common : ℕ := 228881835937500
def massInt (j : ℕ) :=
  (10^11*phiInt*unit*polyN j)/(10^14*common*125*expUpper (j*j) 31250)
def scaled (i : ℤ) : ℝ := massInt i.natAbs/10^11

theorem normal_lower : 0 ≤ rho ∧ rho ≤ unitFactor := by
  have hh := TableBound.normal_box.1
  norm_num [TableBound.cLow,TableBound.prec] at hh
  unfold rho phiInt
  exact ⟨by norm_num,by linarith only [hh]⟩

theorem source_density (hs : p.σ=5) (x : ℝ) :
    dens p x = unitFactor/5/exp (x^2/50) := by
  simp only [dens,gaussianPDFReal,NNReal.coe_mk,sub_zero,hs]
  try erw [NNReal.coe_mk]
  rw [Real.sqrt_mul' _ (sq_nonneg (5:ℝ)),Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 5),
    neg_div,Real.exp_neg,unitFactor]
  norm_num
  ring

theorem source_factor (i : ℤ) :
    factor (site i) = 0.04*((polyN i.natAbs:ℝ)/common) := by
  unfold factor site polyN common
  push_cast
  rw [Nat.cast_natAbs,Int.cast_abs,sq_abs]
  ring

theorem source_exponent (i : ℤ) (hi : i.natAbs ≤ 500) :
    exp (site i ^ 2/50) ≤ amount (expUpper (i.natAbs*i.natAbs) 31250) := by
  have h1 := Nat.mul_le_mul hi hi
  have h2 := exp_upper (i.natAbs*i.natAbs) 31250 (by decide) (h1.trans (by decide))
  convert h2 using 2
  rw [site,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_natAbs,Int.cast_abs,← pow_two,sq_abs]
  ring

theorem mass_floor (j : ℕ) (hp : 0 < amount (expUpper (j*j) 31250)) :
    (massInt j:ℝ)/10^11 ≤ rho/5/amount (expUpper (j*j) 31250)*(0.04*((polyN j:ℝ)/common)) := by
  have h0 := unit_r
  have hb : 0 < (common:ℝ) := by unfold common;norm_num
  unfold amount at hp
  have he : (0:ℝ) < expUpper (j*j) 31250 := by simpa using (lt_div_iff₀ h0).mp hp
  have hj : 0 < 10^14*common*125*expUpper (j*j) 31250 := by
    have hc : 0 < common := by decide
    have ht : 0 < expUpper (j*j) 31250 := by exact_mod_cast he
    positivity
  have ht := Nat.div_mul_le_self (10^11*phiInt*unit*polyN j) (10^14*common*125*expUpper (j*j) 31250)
  change massInt j*(10^14*common*125*expUpper (j*j) 31250) ≤ 10^11*phiInt*unit*polyN j at ht
  have hw : ((massInt j):ℝ)*((10^14*common*125*expUpper (j*j) 31250:ℕ):ℝ)
      ≤ ((10^11*phiInt*unit*polyN j:ℕ):ℝ) := by exact_mod_cast ht
  have hv := (le_div_iff₀ (by exact_mod_cast hj : (0:ℝ) < ((10^14*common*125*expUpper (j*j) 31250:ℕ):ℝ))).mpr hw
  refine le_trans (div_le_div_of_nonneg_right hv (by norm_num : (0:ℝ) ≤ 10^11)) (le_of_eq ?_)
  unfold rho amount
  push_cast
  field_simp
  ring

end Wits.Gaussian.Local.Numbers
end
end
