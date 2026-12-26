/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E17ColFacts

@[expose] public section

/-! E.17, force columns: sums of many slots in one natural number, and the rounding of the weights. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col
open Real (exp)
set_option maxHeartbeats 1000000
set_option autoImplicit false

/-- Slots of `b` bits. -/
def pkf (b n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ i ∈ Finset.range n, f i*2^(b*i)
def dig (b A i : ℕ) : ℕ := (A >>> (b*i)) &&& (2^b-1)

theorem pkf_succ (b n : ℕ) (f : ℕ → ℕ) : pkf b (n+1) f = f 0+pkf b n (fun i => f (i+1))*2^b := by
  unfold pkf
  rw [Finset.sum_range_succ',Finset.sum_mul,add_comm]
  congr 1
  · simp
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc,←pow_add,mul_add,mul_one]

theorem dig_pkf (b n : ℕ) : ∀ (f : ℕ → ℕ) (_ : ∀ i < n, f i < 2^b), ∀ i < n,
    dig b (pkf b n f) i = f i := by
  induction n with
  | zero => intro f _ i hi;omega
  | succ n ih =>
    intro f hf i hi
    have hp : 0 < 2^b := by positivity
    unfold dig
    rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,pkf_succ]
    cases i with
    | zero => rw [mul_zero,pow_zero,Nat.div_one,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (hf 0 hi)]
    | succ i =>
      rw [show b*(i+1) = b+b*i by ring,pow_add,←Nat.div_div_eq_div_mul,
        Nat.add_mul_div_right _ _ hp,Nat.div_eq_of_lt (hf 0 (by omega)),zero_add]
      have h := ih (fun i => f (i+1)) (fun i hi => hf (i+1) (by omega)) i (by omega)
      unfold dig at h
      rwa [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow] at h

/-- A weighted sum of packed numbers is the packed number of the weighted sums. -/
theorem pkf_sum {ι : Type*} (J : Finset ι) (b n : ℕ) (f g : ι → ℕ → ℕ) (u v : ι → ℕ) :
    ∑ j ∈ J, (pkf b n (f j)*u j+pkf b n (g j)*v j) = pkf b n (fun i => ∑ j ∈ J, (f j i*u j+g j i*v j)) := by
  unfold pkf
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-! ### Rounding of the weights -/
def wSum (a b : ℕ) : ℕ := a*b/(a+b)
def w₁N (a b : ℕ) : ℕ := wSum a b*a/(a+b)
def w₀N (a b : ℕ) : ℕ := wSum a b*b/(a+b)

theorem w_total (a b : ℕ) : w₁N a b+w₀N a b ≤ b := by
  unfold w₁N w₀N
  rcases Nat.eq_zero_or_pos (a+b) with h|h
  · obtain rfl : a = 0 := by omega
    obtain rfl : b = 0 := by omega
    simp [wSum]
  have h₁ : wSum a b ≤ b := by
    unfold wSum
    exact Nat.div_le_of_le_mul (by nlinarith only [Nat.zero_le b])
  refine le_trans (Nat.add_div_le_add_div _ _ _) ?_
  refine Nat.div_le_of_le_mul ?_
  rw [←mul_add,mul_comm]
  exact Nat.mul_le_mul_left _ h₁

theorem floor_two {x a d : ℕ} (hd : 0 < d) (ha : a ≤ d) :
    (x:ℝ)/d*a/d-2 ≤ ((x/d*a/d:ℕ):ℝ) ∧ ((x/d*a/d:ℕ):ℝ) ≤ (x:ℝ)/d*a/d := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have ha' : (a:ℝ) ≤ d := by exact_mod_cast ha
  have h₁ : ((x/d:ℕ):ℝ) ≤ (x:ℝ)/d := Nat.cast_div_le
  have h₂ : (x:ℝ)/d ≤ ((x/d:ℕ):ℝ)+1 := by
    rw [div_le_iff₀ hd']
    have := (Nat.lt_div_mul_add (a:=x) hd).le
    have h : (x:ℝ) ≤ ((x/d*d+d:ℕ):ℝ) := by exact_mod_cast this
    push_cast at h ⊢
    linarith only [h]
  have h₃ : ((x/d*a/d:ℕ):ℝ) ≤ ((x/d*a:ℕ):ℝ)/d := Nat.cast_div_le
  have h₄ : ((x/d*a:ℕ):ℝ)/d ≤ ((x/d*a/d:ℕ):ℝ)+1 := by
    rw [div_le_iff₀ hd']
    have := (Nat.lt_div_mul_add (a:=x/d*a) hd).le
    have h : ((x/d*a:ℕ):ℝ) ≤ ((x/d*a/d*d+d:ℕ):ℝ) := by exact_mod_cast this
    push_cast at h ⊢
    linarith only [h]
  rw [Nat.cast_mul] at h₃ h₄
  have hq : (a:ℝ)/d ≤ 1 := (div_le_one hd').mpr ha'
  have hq0 : 0 ≤ (a:ℝ)/d := by positivity
  have h₅ := mul_le_mul_of_nonneg_right h₁ hq0
  have h₆ := mul_le_mul_of_nonneg_right h₂ hq0
  rw [mul_div_assoc] at h₃ h₄
  rw [mul_div_assoc]
  constructor
  · linarith only [h₄,h₆,hq]
  linarith only [h₃,h₅]

theorem w_floor {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    |(w₁N a b:ℝ)-W1 a b| ≤ 2 ∧ |(w₀N a b:ℝ)-W0 a b| ≤ 2 := by
  have h₁ := floor_two (x:=a*b) (a:=a) (d:=a+b) (by omega) (by omega)
  have h₀ := floor_two (x:=a*b) (a:=b) (d:=a+b) (by omega) (by omega)
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have e₁ : ((a*b:ℕ):ℝ)/((a+b:ℕ):ℝ)*a/((a+b:ℕ):ℝ) = W1 a b := by
    unfold W1;push_cast;field_simp;try ring
  have e₀ : ((a*b:ℕ):ℝ)/((a+b:ℕ):ℝ)*b/((a+b:ℕ):ℝ) = W0 a b := by
    unfold W0;push_cast;field_simp;try ring
  rw [e₁] at h₁
  rw [e₀] at h₀
  unfold w₁N w₀N wSum
  exact ⟨abs_le.mpr ⟨by linarith only [h₁.1],by linarith only [h₁.2]⟩,
    abs_le.mpr ⟨by linarith only [h₀.1],by linarith only [h₀.2]⟩⟩

theorem frac_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : a/(a+b) ∈ Icc (0:ℝ) 1 :=
  ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith only [hb])⟩

theorem W1_left {a a' b : ℝ} (ha : 0 < a) (ha' : 0 < a') (hb : 0 < b) :
    |W1 a b-W1 a' b| ≤ |a-a'| ∧ |W0 a b-W0 a' b| ≤ |a-a'| := by
  obtain ⟨x₀,x₁⟩ := frac_le ha hb
  obtain ⟨y₀,y₁⟩ := frac_le ha' hb
  obtain ⟨u₀,u₁⟩ := frac_le hb ha
  obtain ⟨v₀,v₁⟩ := frac_le hb ha'
  have h₁ : W1 a b-W1 a' b = (a-a')*((b/(b+a))*(b/(b+a'))*(a/(a+b)+a'/(a'+b))) := by
    unfold W1;field_simp;try ring
  have h₀ : W0 a b-W0 a' b = (a-a')*((b/(b+a))*(b/(b+a'))*(1-(a/(a+b)+a'/(a'+b)))) := by
    unfold W0;field_simp;try ring
  have ex : a/(a+b) = 1-b/(b+a) := by
    rw [add_comm b a,eq_sub_iff_add_eq,←add_div,div_self (by positivity)]
  have ey : a'/(a'+b) = 1-b/(b+a') := by
    rw [add_comm b a',eq_sub_iff_add_eq,←add_div,div_self (by positivity)]
  set x := b/(b+a)
  set y := b/(b+a')
  have hxy : 0 ≤ x*y := mul_nonneg u₀ v₀
  have hxy' : x*y ≤ 1 := mul_le_one₀ u₁ v₀ v₁
  constructor
  · rw [h₁,abs_mul,ex,ey]
    refine mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨?_,?_⟩)
    · have := mul_nonneg hxy (show 0 ≤ 1-x+(1-y) by linarith only [u₁,v₁])
      linarith only [this]
    have k₁ : x*(1-x) ≤ 1/4 := by linarith only [sq_nonneg (x-1/2)]
    have k₂ : y*(1-y) ≤ 1/4 := by linarith only [sq_nonneg (y-1/2)]
    have k₃ := mul_le_mul k₁ v₁ v₀ (by norm_num)
    have k₄ := mul_le_mul k₂ u₁ u₀ (by norm_num)
    linarith only [k₃,k₄]
  rw [h₀,abs_mul,ex,ey]
  refine mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨?_,?_⟩)
  · have := mul_le_mul_of_nonneg_left (show 1-(1-x+(1-y)) ≥ -1 by linarith only [u₀,v₀]) hxy
    linarith only [this,hxy']
  have := mul_le_mul_of_nonneg_left (show 1-(1-x+(1-y)) ≤ 1 by linarith only [u₁,v₁]) hxy
  linarith only [this,hxy']

theorem W_swap (a b : ℝ) : W1 a b = W0 b a := by
  unfold W1 W0
  rw [add_comm a b]
  ring

theorem W_move {a a' b b' u v : ℝ} (ha : 0 < a) (ha' : 0 < a') (hb : 0 < b) (hb' : 0 < b')
    (h : |a-a'| ≤ u) (k : |b-b'| ≤ v) :
    |W1 a b-W1 a' b'| ≤ u+v ∧ |W0 a b-W0 a' b'| ≤ u+v := by
  have h₁ := W1_left ha ha' hb
  have h₂ := W1_left hb hb' ha'
  rw [←W_swap,←W_swap,W_swap b a',W_swap b' a'] at h₂
  constructor
  · rw [show W1 a b-W1 a' b' = (W1 a b-W1 a' b)+(W1 a' b-W1 a' b') by ring]
    exact (abs_add_le _ _).trans (add_le_add (h₁.1.trans h) (h₂.2.trans k))
  rw [show W0 a b-W0 a' b' = (W0 a b-W0 a' b)+(W0 a' b-W0 a' b') by ring]
  exact (abs_add_le _ _).trans (add_le_add (h₁.2.trans h) (h₂.1.trans k))

theorem W_scale {c a b : ℝ} (hc : 0 < c) : W1 (c*a) (c*b) = c*W1 a b ∧ W0 (c*a) (c*b) = c*W0 a b := by
  unfold W1 W0
  rw [←mul_add]
  by_cases h : a+b = 0
  · rw [h];simp
  constructor <;> (field_simp;try ring)

/-- Atoms at scale `2^128`: `p`, `q` for the two Gaussians and `e` for the ratio. -/
def Near (p : ℕ) (x : ℝ) : Prop := 0 < p ∧ |(p:ℝ)-340282366920938463463374607431768211456*x| ≤ 128

/-- Weight of the first Gaussian. -/
def aN (e p : ℕ) : ℕ := (e*p) >>> 128+1

theorem aN_ok {e p : ℕ} {t x : ℝ} (hp : Near p x) (hx : x ∈ Icc (0:ℝ) 1) (ht : 0 < t) (ht' : t ≤ 9000000)
    (he : |(e:ℝ)-340282366920938463463374607431768211456*t| ≤ 268435456) :
    |(aN e p:ℝ)-340282366920938463463374607431768211456*(t*x)| ≤ 1500000000 := by
  have h₁ : (((e*p) >>> 128:ℕ):ℝ) ≤ (e*p:ℝ)/340282366920938463463374607431768211456 := by
    rw [Nat.shiftRight_eq_div_pow]
    refine Nat.cast_div_le.trans (le_of_eq ?_)
    norm_num
  have h₂ : (e*p:ℝ)/340282366920938463463374607431768211456 ≤ (((e*p) >>> 128:ℕ):ℝ)+1 := by
    rw [div_le_iff₀ (by norm_num),Nat.shiftRight_eq_div_pow]
    have := (Nat.lt_div_mul_add (a:=e*p) (b:=2^128) (by positivity)).le
    have h : ((e*p:ℕ):ℝ) ≤ ((e*p/2^128*2^128+2^128:ℕ):ℝ) := by exact_mod_cast this
    push_cast at h ⊢
    linarith only [h]
  have hs : (e*p:ℝ)/340282366920938463463374607431768211456-
      340282366920938463463374607431768211456*(t*x) =
      ((e:ℝ)-340282366920938463463374607431768211456*t)*x+
      t*((p:ℝ)-340282366920938463463374607431768211456*x)+
      ((e:ℝ)-340282366920938463463374607431768211456*t)*
        ((p:ℝ)-340282366920938463463374607431768211456*x)/340282366920938463463374607431768211456 := by
    field_simp
    try ring
  have a₁ := mul_le_mul he (show |x| ≤ 1 by rw [abs_of_nonneg hx.1];exact hx.2) (abs_nonneg _) (by norm_num)
  have a₂ := mul_le_mul (show |t| ≤ 9000000 by rw [abs_of_pos ht];exact ht') hp.2 (abs_nonneg _) (by norm_num)
  have a₃ := mul_le_mul he hp.2 (abs_nonneg _) (by norm_num)
  rw [←abs_mul] at a₁ a₂ a₃
  obtain ⟨b₁,c₁⟩ := abs_le.mp a₁
  obtain ⟨b₂,c₂⟩ := abs_le.mp a₂
  obtain ⟨b₃,c₃⟩ := abs_le.mp a₃
  unfold aN
  push_cast
  exact abs_le.mpr ⟨by linarith only [h₂,hs,b₁,b₂,b₃],by linarith only [h₁,hs,c₁,c₂,c₃]⟩

theorem weight_ok {e p q : ℕ} {t x y : ℝ} (hp : Near p x) (hq : Near q y) (hx : x ∈ Icc (0:ℝ) 1)
    (hx' : 0 < x) (hy : 0 < y) (ht : 0 < t) (ht' : t ≤ 9000000)
    (he : |(e:ℝ)-340282366920938463463374607431768211456*t| ≤ 268435456) :
    |(w₁N (aN e p) q:ℝ)-340282366920938463463374607431768211456*W1 (t*x) y| ≤ 1600000000 ∧
    |(w₀N (aN e p) q:ℝ)-340282366920938463463374607431768211456*W0 (t*x) y| ≤ 1600000000 := by
  have h₁ := aN_ok hp hx ht ht' he
  have hpos : 0 < aN e p := Nat.succ_pos _
  have hpos' : (0:ℝ) < aN e p := by exact_mod_cast hpos
  have hqp : (0:ℝ) < q := by exact_mod_cast hq.1
  obtain ⟨f₁,f₀⟩ := w_floor hpos hq.1
  obtain ⟨g₁,g₀⟩ := W_move (a':=340282366920938463463374607431768211456*(t*x))
    (b':=340282366920938463463374607431768211456*y) hpos' (by positivity) hqp (by positivity) h₁ hq.2
  obtain ⟨s₁,s₀⟩ := W_scale (c:=340282366920938463463374607431768211456) (a:=t*x) (b:=y) (by norm_num)
  rw [s₁] at g₁
  rw [s₀] at g₀
  constructor
  · exact (abs_sub_le _ _ _).trans ((add_le_add f₁ g₁).trans (by norm_num))
  exact (abs_sub_le _ _ _).trans ((add_le_add f₀ g₀).trans (by norm_num))
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col
