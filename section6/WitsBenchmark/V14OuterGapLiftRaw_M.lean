/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14OuterGapRaw

@[expose] public section

/-! ### V14OuterGapLiftRaw -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap
namespace Lift

def fixed : ℤ := 2000000*2^24
def e (x : ℤ) := (recur (unit * (fixed+x).toNat / fixed.toNat) 24:ℤ)
def q (x : ℤ) := (x:ℝ)/1000
def amount (x : ℤ) := (x:ℝ)/1000000000
def sumAmount (x : ℤ) := (x:ℝ)/1000000000000
def ex (x : ℤ) := (x:ℝ)/1000000000000000

structure Entry where
  len : ℤ
  t : ℤ
  h : ℤ
  f : ℤ
  price : ℤ

def band (l u z y : ℤ) (a : Entry) : Bool :=
  let w := max (y+u) 0
  let b := max (-(z+l)) 0
  let e₁ := e (-482*w)
  let e₂ := e (-w^2)
  let e₃ := e (-482*b)
  0 ≤ a.t && 0 ≤ a.h && 1000000 ≤ 2*a.t*(a.t-w) &&
  0 < e₁*e₂*e₃ &&
  1036*(47000*e₂+6*a.t*e₁)*10^30 ≤ a.h*e₁*e₂*e₃

def low (z y : ℤ) := max (max z (-y)) 0
def high (z y : ℤ) := max (-z) y
def linear (l u z c : ℤ) (cv left : Bool) :=
  if cv then 2*z*10^6+(if left then min (l*c) (u*c) else max (l*c) (u*c))
  else 10^9+1000*(if left then min (l*z) (u*z) else max (l*z) (u*z))

def coeff (z y : ℤ) (cv left : Bool) :=
  if cv then (if left then low z y else high z y)^2-10^6 else z*1000

def curvature (l u z y t : ℤ) (cv : Bool) :=
  coeff z y cv true * 10^12+t*e (-(2*max (l*y) (u*y)+u^2))

def vertex (l u z y K A : ℤ) (a : Entry) : Bool :=
  (max A 0)^2*10^9 ≤ 2*K*a.f ||
  (band l u z y a && K*a.h ≤ A*10^18 && a.h*(2*A*10^18-K*a.h) ≤ 2*a.f*10^27)

def debit (l u z y t : ℤ) (cv : Bool) (a : Entry) : Bool :=
  let k := curvature l u z y t cv
  let m := linear l u z (coeff z y cv true) cv true
  let n := linear l u y (coeff z y cv false) cv false
  0 < k && 0 ≤ a.f && 0 ≤ a.price &&
    (min m 0)^2*10^9 ≤ 2*k*a.f && vertex l u z y k n a &&
    39895*10^10*a.f ≤ a.price * e ((low z y)^2)

def credit (l u z y : ℤ) (a : Entry) : Bool :=
  a.price = 0 || (band l u z y a &&
    a.price*10^29 ≤ 39894*e (-(high z y)^2)*(max (l*10^6-a.h) 0)^2)

def check (l u t z : ℤ) (a : Entry) :=
  let y := z+a.len
  0 < a.len && (if t = 0 then credit l u z y a else debit l u z y t (1000 < t) a)

def cover (l u t z : ℤ) : List Entry → Bool
  | [] => z == 5000
  | a::as => check l u t z a && cover l u t (z+a.len) as

def total : List Entry → ℤ
  | [] => 0
  | a::as => a.price*a.len + total as

def approve (l u t : ℤ) (L : List Entry) := 0 ≤ l && l ≤ u && cover l u t (-5000) L &&
  if t = 0 then
    (220000000000 + 64300000000 + 40000*u*(12800-u)) < total L
  else
    let v := total L + 110000000*t + 100000000
    if 1000 < t then v + 134130000000 < 10^12
    else v + 50400000000 < 1040000000*l-256000000000

end Lift
end Gap

end Wits.Gaussian.V14.Outer
end
end

/-! ### V14OuterGapWeights -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap

variable {z : ℝ} {g G b j : ℕ}

def likelihood (j z : ℝ) := Real.exp (j*z-j^2/2)
def gain (G z : ℝ) := G * likelihood G z

theorem part_bound (b G : ℕ) (hz : tick j ≤ z) :
    val (part b G j) / 100 ≤ b * gain (tick G) z := by
  have hi : val (ar (G*(G-2*j))) ≤ likelihood (tick G) z := by
    refine (ar_bound _).trans (Real.exp_le_exp.mpr ?_)
    have hh : (G:ℝ)-2*j ≤ ((G-2*j:ℕ):ℝ) := by
      rcases le_total (2*j) G with h|h
      · rw [Nat.cast_sub h];push_cast; exact le_rfl
      · have h' := Nat.cast_le (α:=ℝ) |>.mpr h
        push_cast at h'
        linarith only [h',Nat.cast_nonneg (α:=ℝ) (G-2*j)]
    rw [Nat.cast_mul]
    unfold tick at hz ⊢
    linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg G),
      mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg G)]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hi (tick_nonneg G)) (Nat.cast_nonneg b))
  unfold val part tick
  push_cast
  exact le_of_eq (by ring)

theorem core {u g q t : ℝ} (hu : 0 < u) (hg : 0 < g) (hq : 0 ≤ q) (ht : 0 ≤ t)
    (he : t*(100*(g*u+q)) ≤ g*q*u) :
    t/u ≤ g/100 ∧ (g/100)*(t/u) ≤ (g/100 - t/u)*(q/u/100) := by
  have hs : t * (100*g*u) ≥ 0 := by positivity
  constructor
  · rw [div_le_div_iff₀ hu (by norm_num)]
    by_contra! h
    linarith only [hs,he,mul_le_mul_of_nonneg_right h.le hq,
      mul_pos (show 0 < 100*g*u by positivity) (show 0 < t by nlinarith [mul_pos hg hu])]
  · field_simp
    grind

theorem trace_bound (hg : 0 < tick g) (hz : tick j ≤ z) :
    val (trace g G b j) ≤ tick g ∧ tick g * val (trace g G b j) ≤
    (tick g - val (trace g G b j)) * ((b:ℝ) * gain (tick G) z) := by
  have hh := lower_div (g*part b G j*unit) (100*(g*unit+part b G j))
  push_cast at hh
  have hi := core unit_pos (show (0:ℝ) < g by unfold tick at hg;linarith) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) hh
  exact ⟨hi.1,hi.2.trans (mul_le_mul_of_nonneg_left (part_bound b G hz) (sub_nonneg.mpr hi.1))⟩

theorem active (h : 100*unit ≤ j*trace g G b j) (hz : tick j ≤ z) :
    1 ≤ z * val (trace g G b j) := by
  apply le_trans _ (mul_le_mul_of_nonneg_right hz (val_nonneg _))
  rw [tick,val,div_mul_div_comm,le_div_iff₀ (by have hu := unit_pos;positivity),one_mul]
  exact_mod_cast h

end Gap

end Wits.Gaussian.V14.Outer
end
end
