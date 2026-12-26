/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14RayBell_M

@[expose] public section

/-! ### V14RayCalibration -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
open Parameters Reference Central Outer Signal Packet Source Allocation
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t y : ℝ} {j : Bin} {n r k m : ℕ} {i : Bool}

def coefA (i : Bool) : ℕ := if i then 33909249125 else 33803154331
def coefM (i : Bool) : ℕ := if i then 33932394370 else 34037294473
def coefB (i : Bool) : ℕ := if i then 10147340706 else 10193684806
def lowerLoc (i : Bool) : ℕ := if i then 446083 else 446058
def upperLoc (i : Bool) : ℕ := if i then 446090 else 446115
def meanH (i : Bool) : ℕ := if i then 446097 else 446124
def meanG (i : Bool) : ℕ := if i then 446120 else 446431

def coord (k : ℕ) : ℝ := (k:ℝ)/10000
def nearBase (k : ℕ) :=
  if k ≤ 470000 then 8037588000000 * small (dist k 358980) else 0
def lowerA (i : Bool) (k : ℕ) :=
  coefA i * min (small (dist k (lowerLoc i))) (small (dist (k-20) (upperLoc i)))
def upperM (i : Bool) (k : ℕ) := coefB i * coefM i * large (dist k (lowerLoc i))
def rawLow (i : Bool) (k : ℕ) :=
  10^13 * (1000 * nearBase k + lowerA i k) / (1000 * Rule.S)
def rawHigh (i : Bool) (k : ℕ) :=
  10^13 * (coefA i * small (dist k (lowerLoc i))) / (1000 * Rule.S)
def meanCode (i : Bool) (k : ℕ) :=
  if k < 445900 then
    let p := 10^13 * nearBase k
    meanH i * 10000 - ((meanH i-359600)*10000*p / (p + upperM i k))
  else if k ≤ 470000 then meanH i * 10000 else meanG i * 10000

theorem coord_l (i : Bool) : coord (lowerLoc i) = (rates i).l := by
  cases i <;> norm_num [coord,lowerLoc,rates]
theorem coord_u (i : Bool) : coord (upperLoc i) = (rates i).u := by
  cases i <;> norm_num [coord,upperLoc,rates]
theorem coord_h (i : Bool) : coord (meanH i) = (rates i).H := by
  cases i <;> norm_num [coord,meanH,rates]
theorem coord_g (i : Bool) : coord (meanG i) = (rates i).G := by
  cases i <;> norm_num [coord,meanG,rates]
theorem coefA_eq (i : Bool) : (coefA i:ℝ) = 10^26*(rates i).A := by
  cases i <;> norm_num [coefA,rates]
theorem coefMB_eq (i : Bool) :
    (coefB i:ℝ)*(coefM i:ℝ) = 10^36*((rates i).B*(rates i).M) := by
  cases i <;> norm_num [coefB,coefM,rates]

theorem u_mul (n k : ℕ) : unit (n*k) = n*unit k := by
  rw [unit,unit,Nat.cast_mul,mul_div_assoc]
theorem u_add (n k : ℕ) : unit (n+k) = unit n+unit k := by
  rw [unit,unit,unit,Nat.cast_add,add_div]

theorem move (k n : ℕ) : unit (small (dist k n)) ≤ φ (coord n) (coord k) :=
  small_le (dist_sq k n)

theorem near_le (k : ℕ) : unit (nearBase k) ≤ 10^23 * nearDensity (coord k) := by
  have he : coord k ≤ 47 ↔ k ≤ 470000 := by
    rw [coord,div_le_iff₀ (by norm_num : (0:ℝ) < 10000)]
    norm_num
  simp only [nearBase,nearDensity,he]
  split_ifs
  · have hh := move k 358980
    rw [show coord 358980=35.898 by norm_num [coord]] at hh
    rw [u_mul]
    push_cast
    linarith only [hh]
  norm_num [unit]

theorem lowerA_le (i : Bool) (hk : 20 ≤ k) :
    unit (lowerA i k) ≤
      10^26 * ((rates i).A * min (φ (rates i).l (coord k)) (φ (rates i).u (coord k-0.002))) := by
  have ho : coord (k-20) = coord k-0.002 := by
    unfold coord
    rw [Nat.cast_sub hk]
    push_cast
    ring
  have h₀ := move k (lowerLoc i)
  have h₁ := move (k-20) (upperLoc i)
  rw [coord_l] at h₀
  rw [coord_u,ho] at h₁
  rw [lowerA,u_mul,←mul_assoc,←coefA_eq]
  refine mul_le_mul_of_nonneg_left (le_min (le_trans ?_ h₀) (le_trans ?_ h₁)) (by positivity)
  · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (min_le_left ..)) Rule.positive.le
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (min_le_right ..)) Rule.positive.le

theorem upperM_le (i : Bool) (k : ℕ) :
    10^36 * farUpper (rates i) (coord k) ≤ unit (upperM i k) := by
  have h : φ (coord (lowerLoc i)) (coord k) ≤ unit (large (dist k (lowerLoc i))) :=
    le_large (dist_sq k (lowerLoc i))
  rw [coord_l] at h
  rw [upperM,u_mul,Nat.cast_mul,farUpper,←mul_assoc,←coefMB_eq]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem rescale (n : ℕ) : ((10^13*n/(1000*Rule.S):ℕ):ℝ) ≤ 10^10 * unit n := by
  have h := div_lower (10^13*n) (1000*Rule.S)
  rw [unit,←mul_div_assoc,le_div_iff₀ Rule.positive]
  push_cast at *
  linarith only [h]

theorem low_bound (i : Bool) (hk : 20 ≤ k) :
    (rawLow i k:ℝ)/10^36 ≤ floor (rates i) (coord k) := by
  have h := rescale (1000*nearBase k+lowerA i k)
  rw [u_add,u_mul] at h
  rw [rawLow,div_le_iff₀ (by norm_num : (0:ℝ)<10^36),floor]
  push_cast at h
  linarith only [h,near_le k,lowerA_le i hk]

theorem high_bound (i : Bool) (k : ℕ) :
    (rawHigh i k:ℝ)/10^36 ≤ (highWindow i).density (coord k) := by
  have h := rescale (coefA i * small (dist k (lowerLoc i)))
  rw [u_mul] at h
  have he := move k (lowerLoc i)
  rw [coord_l] at he
  have ha := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) (coefA i))
  rw [coefA_eq] at h ha
  change (rawHigh i k:ℝ)/10^36 ≤ (rates i).A * φ (rates i).l (coord k)
  rw [rawHigh,div_le_iff₀ (by norm_num : (0:ℝ)<10^36)]
  linarith only [h,ha]

end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
end
end

/-! ### V14RayHarmonic -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
open Parameters Reference Central Outer Signal Packet Source Allocation
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t y : ℝ} {j : Bin} {n r k m : ℕ} {i : Bool}
variable {p v z l h : ℕ}

def normalCode (d : ℕ) := 10^13 * small d / Rule.S
def harmCode (t p l : ℕ) := t*p/(p+(l*t+9999999999)/10000000000)
def entry (v z p l h : ℕ) :=
  harmCode (normalCode (dist z v)) p l * (10000*v-h)^2

theorem code_le (n : ℕ) : (normalCode n:ℝ)/10^13 ≤ unit (small n) := by
  have h := div_lower (10^13 * small n) Rule.S
  rw [unit,normalCode,div_le_div_iff₀ (by norm_num) Rule.positive]
  push_cast at *
  linarith only [h]

theorem cross (t p l : ℕ) : (harmCode t p l:ℝ) * ((p:ℝ)*10^10 + (l:ℝ)*t) ≤
    (t:ℝ)*p*10^10 := by
  have he := Nat.lt_mul_div_succ (l*t+9999999999) (by decide : 0 < 10000000000)
  have h : l*t ≤ (l*t+9999999999)/10000000000 * 10000000000 := by omega
  have h₁ : p*10000000000+l*t ≤ (p+(l*t+9999999999)/10000000000)*10000000000 := by
    rw [add_mul]
    exact Nat.add_le_add_left h _
  have h₂ := Nat.mul_le_mul_right 10000000000
    (Nat.div_mul_le_self (t*p) (p+(l*t+9999999999)/10000000000))
  rw [Nat.mul_assoc (_/_)] at h₂
  exact_mod_cast (Nat.mul_le_mul_left (harmCode t p l) h₁).trans h₂

theorem raw_le (k p l : ℕ) (hu : 0 < x) (hd : 0 < y)
    (ha : (k:ℝ)/10^13 ≤ x) (hb : (p:ℝ)/10^36 ≤ y) :
    (harmCode k p l:ℝ)/10^13 ≤ rate x y ((l:ℝ)/10^33) := by
  by_cases hp : p = 0
  · rw [hp]
    simp only [harmCode,mul_zero,Nat.zero_div,Nat.cast_zero,zero_div]
    exact (fraction hu hu hd (by positivity)).1
  have hh : (0:ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
  have ht : (harmCode k p l:ℝ)/10^13 ≤
      rate ((k:ℝ)/10^13) ((p:ℝ)/10^36) ((l:ℝ)/10^33) := by
    rw [rate,div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith only [cross k p l]
  refine ht.trans (le_trans ?_ (b:=rate x ((p:ℝ)/10^36) ((l:ℝ)/10^33)) ?_)
  · rw [rate,rate,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg ((p:ℝ)/10^36))]
  rw [rate,rate,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hb (mul_nonneg (by positivity : (0:ℝ) ≤ l/10^33) (sq_nonneg x))]

theorem entry_le (hy : 0 < y) (hb : (p:ℝ)/10^36 ≤ y) (hx : x ≤ (h:ℝ)/10^8) (l v z : ℕ) :
    (entry v z p l h:ℝ)/10^29 ≤
      rate (φ ((v:ℝ)/10000) ((z:ℝ)/10000)) y ((l:ℝ)/10^33) *
        (max 0 ((v:ℝ)/10000-x))^2 := by
  have he : (↑(10000*v-h:ℕ):ℝ)/10^8 ≤ max 0 ((v:ℝ)/10000-x) := by
    rcases le_total h (10000*v) with h₀|h₀
    · rw [Nat.cast_sub h₀]
      push_cast
      refine le_trans ?_ (le_max_right _ _)
      linarith only [hx]
    rw [Nat.sub_eq_zero_of_le h₀,Nat.cast_zero,zero_div]
    exact le_max_left _ _
  have hp := raw_le _ p l (phi_pos ..) hy ((code_le _).trans (small_le (dist_sq z v))) hb
  refine le_trans ?_ (mul_le_mul hp (pow_le_pow_left₀ (by positivity) he 2) (sq_nonneg _)
    (le_trans (by positivity) hp))
  unfold entry
  push_cast
  exact le_of_eq (by ring)

end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
end
end
