/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.CP51Shell_T
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecificLimits.Normed
public import WitsBenchmark.V14NewGramLebesgue
public import WitsBenchmark.V14NewGramSums
public import Mathlib.MeasureTheory.Order.Group.Lattice

@[expose] public section

-- V14NewGramCotangent a977bc5cecaa4798203559ddf8dbcdf0d2de63b13e16f6eb989b71bd6aef3e96
section
open Set Real Finset
noncomputable section
namespace Wits.Gaussian.V14.Interpolation
set_option maxHeartbeats 5000000
set_option maxRecDepth 7000
variable {n : ℕ} {a x : ℝ}

def term (n : ℕ) (x : ℝ) := cot (π/(2*(n:ℝ))*x)/(2*(n:ℝ))
def cSum (n : ℕ) (a : ℝ) :=
  ∑ i ∈ range n, (term n ((i:ℝ)+a)+term n ((i:ℝ)+1-a))

theorem term_upper (hx : 0 < x) (hu : x ≤ n) :
    term n x ≤ 1/x/π - π/(12*(n:ℝ)^2)*x - π^3/(720*(n:ℝ)^4)*x^3 := by
  have hn := hx.trans_le hu
  have hb : π/(2*(n:ℝ))*x ≤ π/2 := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_left hu pi_pos.le]
  apply le_trans (div_le_div_of_nonneg_right (cot_upper (by positivity) hb)
    (show (0:ℝ) ≤ 2*n by positivity))
  apply le_of_eq
  field_simp
  ring

theorem pair_upper (h : a ∈ Ioo (0:ℝ) 1) (i : ℕ) (hi : i ∈ range n) :
    term n ((i:ℝ)+a)+term n ((i:ℝ)+1-a) ≤
      pairInv a i/π - π/(12*(n:ℝ)^2)*oddTerm i - π^3/(2880*(n:ℝ)^4)*(oddTerm i)^3 := by
  have b : (i:ℝ)+1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hi)
  have z : 0 ≤ (i:ℝ) := Nat.cast_nonneg _
  have t := term_upper (n:=n) (add_pos_of_nonneg_of_pos z h.1) (by linarith [h.2])
  have u := term_upper (n:=n) (show 0 < (i:ℝ)+1-a by linarith [h.2]) (by linarith [h.1])
  rw [show π^3/(2880*(n:ℝ)^4) = π^3/(720*(n:ℝ)^4)/4 by
    have nn : (0:ℝ)<n := by linarith
    field_simp
    ring]
  have e := mul_le_mul_of_nonneg_left (cubic_pair a i)
    (show (0:ℝ) ≤ π^3/(720*(n:ℝ)^4) by positivity)
  unfold pairInv oddTerm
  unfold oddTerm at e
  rw [add_div]
  linarith only [e,t,u]

def deduction (n : ℕ) : ℝ := π^3/1440*(1-1/(2*(n:ℝ)^2))
def tailLevel (n : ℕ) : ℝ := (2*H n-1-1/n)/π-π/12-deduction n

theorem sum_upper (hn : 0 < n) (h : a ∈ Ioo (0:ℝ) 1) :
    cSum n a ≤ (1/a + 1/(1-a))/π + tailLevel n := by
  have v := sum_le_sum (s:=range n) (pair_upper h)
  have d : ∑ i ∈ range n, pairInv a i/π = (∑ i ∈ range n, pairInv a i)/π := by
    simp only [div_eq_mul_inv,←sum_mul]
  rw [sum_sub_distrib,sum_sub_distrib,d,←mul_sum,←mul_sum,odd_total,odd_cubes] at v
  have x : π/(12*(n:ℝ)^2)*(n:ℝ)^2 = π/12 := by field_simp
  have y : π^3/(2880*(n:ℝ)^4)*((n:ℝ)^2*(2*(n:ℝ)^2-1)) = deduction n := by
    unfold deduction
    field_simp
    ring
  rw [x,y] at v
  refine le_trans v ?_
  unfold tailLevel
  have b := div_le_div_of_nonneg_right (reciprocal_sum h hn) pi_pos.le
  rw [add_div] at b
  linarith only [b]

/-- Bound the full off-node cotangent sum. Keep the sine factor on both
    corrections until the sign of the remaining bracket has been established. -/
theorem cotangent_bound (hn : 2 ≤ n) (h : a ∈ Ioo (0:ℝ) 1) :
    sin (π*a)*cSum n a ≤ level n := by
  have hp := h.1
  have hu := sub_pos.mpr h.2
  have hs := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hp)
    ((mul_lt_mul_of_pos_left h.2 pi_pos).trans_eq (mul_one π))
  apply le_trans (mul_le_mul_of_nonneg_left (sum_upper (by omega : 0<n) h) hs.le)
  rw [mul_add]
  have f : sin (π*a)*((1/a + 1/(1-a))/π) ≤ 4/π := by
    refine (mul_le_mul_of_nonneg_right (sine_parabola (Ioo_subset_Icc_self h))
      (by positivity : 0 ≤ (1/a + 1/(1-a))/π)).trans ?_
    apply le_of_eq
    field_simp
    ring
  have g := mul_le_of_le_one_left (show 0 ≤ tailLevel n from leading hn) (sin_le_one (π*a))
  refine le_trans (add_le_add f g) ?_
  unfold level tailLevel deduction
  exact le_of_eq (by ring)

end Wits.Gaussian.V14.Interpolation

end
end

-- V14NewGramRotate 90543314ddf9484c3a32f5c8fab928ce285fef052f39210c3f72ab38a3d44c11
section
open Set Real Finset
noncomputable section
namespace Wits.Gaussian.V14.Interpolation
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {n : ℕ} {a : ℝ}

def circle (n : ℕ) (f : ℝ → ℝ) (x : ℝ) := ∑ i ∈ range (n+n), f (x+i)
def endPair (n : ℕ) (f : ℝ → ℝ) (x : ℝ) (j : ℕ) :=
  (if j=n then 0 else f (x+j)) + (if j=0 then 0 else f (x-j))

theorem circle_step {f : ℝ → ℝ} (hp : ∀ x, f (x+2*n) = f x) (x : ℝ) :
    circle n f (x+1) = circle n f x := by
  have h := sum_range_succ (fun i : ℕ => f (x+i)) (n+n)
  rw [sum_range_succ',Nat.cast_add,Nat.cast_zero,add_zero,
    show x+((n:ℝ)+n) = x+2*n by ring,hp] at h
  have b := add_right_cancel h
  refine Eq.trans ?_ b
  unfold circle
  exact sum_congr rfl fun i _ => congrArg f (by push_cast; ring)

theorem circle_rotate {f : ℝ → ℝ} (hp : ∀ x, f (x+2*n) = f x) (a : ℝ) (m : ℕ) :
    circle n f (a+m) = circle n f a := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.cast_succ,←add_assoc,circle_step hp,ih]

theorem endpoints {f : ℝ → ℝ} (hp : ∀ x, f (x+2*n) = f x) (x : ℝ) :
    (∑ j ∈ range (n+1), endPair n f x j) = circle n f x := by
  unfold endPair circle
  rw [sum_add_distrib,sum_range_succ,sum_range_succ' (fun i : ℕ => if i=0 then 0 else f (x-i)),
      if_pos rfl,if_pos rfl,add_zero,add_zero,sum_range_add]
  congr 1
  · exact sum_congr rfl fun i hi => if_neg (Finset.mem_range.mp hi).ne
  · rw [←sum_range_reflect (fun i : ℕ => f (x+↑(n+i)))]
    refine sum_congr rfl fun j hj => ?_
    rw [if_neg (Nat.succ_ne_zero j),←hp (x-↑(j+1))]
    apply congrArg f
    rw [Finset.mem_range] at hj
    rw [show n+(n-1-j) = (n+n)-(j+1) by omega,Nat.cast_sub (by omega)]
    push_cast
    ring

theorem circle_fold {g : ℝ → ℝ} (hp : ∀ x, g (x+2*n) = g x) (ho : ∀ x, g (-x) = -g x)
    (h : ∀ t : ℝ, 0 < t → t ≤ n → 0 ≤ g t) (ha : a ∈ Ioo (0:ℝ) 1) :
    circle n (fun x => |g x|) a =
      ∑ i ∈ range n, (g (i+a)+g ((i:ℝ)+1-a)) := by
  unfold circle
  rw [sum_range_add,sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    have b : (i:ℝ)+1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hi)
    change |g (a+(i:ℝ))| = g (i+a)
    rw [add_comm a,abs_of_nonneg (h ((i:ℝ)+a) (add_pos_of_nonneg_of_pos (Nat.cast_nonneg i) ha.1)
       (by linarith only [b,ha.2]))]
  · rw [←sum_range_reflect (fun i : ℕ => |g (a+↑(n+i))|)]
    refine sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have b : (j:ℝ)+1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hj
    have u : 0 < (j:ℝ)+1-a := by linarith [ha.2,Nat.cast_nonneg (α:=ℝ) j]
    have e : a+↑(n+(n-1-j)) = -((j:ℝ)+1-a) + 2*n := by
      rw [show n+(n-1-j) = (n+n)-(j+1) by omega,Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [e,hp,ho,abs_neg,abs_of_nonneg (h _ u (by linarith only [b,ha.1]))]
end Wits.Gaussian.V14.Interpolation

end
end

-- V14NewGramCardinal 2a7cd3f38160e26be0121a32ce21677c13a34f0cf476921e542d005715629f4e
section
open Set Real Finset
noncomputable section
namespace Wits.Gaussian.V14.Interpolation
set_option maxHeartbeats 5000000
set_option maxRecDepth 9000
variable {n : ℕ} {a x θ : ℝ}

theorem period (hn : 0 < n) (x : ℝ) : term n (x+2*n) = term n x := by
  unfold term
  have e : π/(2*(n:ℝ))*(x+2*n) = π/(2*(n:ℝ))*x+π := by field_simp
  rw [e,cot_eq_cos_div_sin,cot_eq_cos_div_sin,cos_add_pi,sin_add_pi,neg_div_neg_eq]

theorem odd_term (n : ℕ) (x : ℝ) : term n (-x) = -term n x := by
  unfold term
  rw [mul_neg,cot_eq_cos_div_sin,cot_eq_cos_div_sin,cos_neg,sin_neg,div_neg,neg_div]

theorem positive_term (x : ℝ) (hx : 0 < x) (hu : x ≤ n) : 0 ≤ term n x := by
  have hn := hx.trans_le hu
  have hb : π/(2*(n:ℝ))*x ≤ π/2 := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_left hu pi_pos.le]
  have ht : 0 < π/(2*(n:ℝ))*x := by positivity
  unfold term
  rw [cot_eq_cos_div_sin]
  exact div_nonneg (div_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],hb⟩)
    (sin_pos_of_pos_of_lt_pi ht (by linarith)).le) (by positivity)

def weight (n j : ℕ) : ℝ := if j=0 ∨ j=n then 1/2 else 1
def node (n : ℕ) (x : ℝ) := π*x/n
def cardinalAbs (n j : ℕ) (θ : ℝ) : ℝ :=
  if θ = node n j then 1
  else weight n j * |sin ((n:ℝ)*θ) * sin θ / (n * (cos θ - cos (node n j)))|

theorem split_sine {r s : ℝ} (h : cos (r+s) ≠ cos (r-s)) :
    sin (r+s)/(cos (r-s)-cos (r+s)) = (cot r + cot s)/2 := by
  rw [cos_add,cos_sub] at h
  have hr : sin r ≠ 0 := by intro e;apply h;rw [e];ring
  have hs : sin s ≠ 0 := by intro e;apply h;rw [e];ring
  rw [sin_add,cot_eq_cos_div_sin,cot_eq_cos_div_sin,
      show cos (r-s)-cos (r+s) = 2*sin r*sin s by rw [cos_add,cos_sub]; ring]
  field_simp
  ring

theorem resolution (hn : 0 < n) {y : ℝ} (h : cos (node n x) ≠ cos (node n y)) :
    sin (node n x)/(n * (cos (node n y) - cos (node n x))) =
    term n (x+y) + term n (x-y) := by
  let r := π/(2*(n:ℝ))*(x+y)
  let s := π/(2*(n:ℝ))*(x-y)
  have a : r+s = node n x := by unfold r s node; field_simp; ring
  have b : r-s = node n y := by unfold r s node; field_simp; ring
  have e := split_sine (r:=r) (s:=s) (by rwa [a,b])
  rw [a,b] at e
  rw [mul_comm (n:ℝ),←div_div, e]
  change (cot r + cot s) / 2 / (n:ℝ) = cot r / (2*n) + cot s / (2*n)
  ring

theorem paired (hn : 0 < n) (x : ℝ) (j : ℕ) :
    weight n j * |term n (x+j) + term n (x-j)| ≤
      endPair n (fun t => |term n t|) x j := by
  unfold weight endPair
  by_cases h : j=0
  · subst j
    simp [hn.ne',Ne.symm hn.ne',←two_mul,abs_mul]
  by_cases e : j=n
  · subst j
    have w : term n (x+n) = term n (x-n) := by
      rw [←period hn (x-n),show x-(n:ℝ)+2*n=x+n by ring]
    simp [h,w,←two_mul,abs_mul]
  simp only [h,e,or_self,if_false,one_mul]
  exact abs_add_le _ _

end Wits.Gaussian.V14.Interpolation

end
end

-- V14NewGramNorm 8cfc3d40512d86bc865a7aad622e91b77f709811ef9fee8e07e498a037e23fcf
section
open Set Real Finset
noncomputable section
namespace Wits.Gaussian.V14.Interpolation
set_option maxHeartbeats 5000000
set_option maxRecDepth 7000
variable {n m : ℕ} {a x θ : ℝ}

private theorem inject (hn : 0 < n) : Function.Injective (node n) := by
  intro u v e
  unfold node at e
  have np : (n:ℝ) ≠ 0 := by positivity
  rw [div_eq_div_iff np np] at e
  exact mul_left_cancel₀ pi_pos.ne' (mul_right_cancel₀ np e)

private theorem scaled (hn : 0 < n) (hx : x ∈ Icc (0:ℝ) n) : node n x ∈ Icc (0:ℝ) π := by
  refine ⟨div_nonneg (mul_nonneg pi_pos.le hx.1) (Nat.cast_nonneg _),?_⟩
  rw [node,div_le_iff₀ (by positivity : (0:ℝ)<n)]
  exact mul_le_mul_of_nonneg_left hx.2 pi_pos.le

private theorem frequency (hn : 0 < n) (x : ℝ) : (n:ℝ)*node n x = π*x := by
  unfold node
  field_simp

theorem at_node (hn : 0 < n) (hm : m ≤ n) :
    ∑ j ∈ range (n+1), cardinalAbs n j (node n m) = 1 := by
  rw [sum_eq_single_of_mem m (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))]
  · simp [cardinalAbs]
  intro j _ h
  have ne : node n m ≠ node n j := fun e => h (Nat.cast_injective (inject hn e.symm))
  rw [cardinalAbs,if_neg ne,frequency hn,mul_comm π,Real.sin_nat_mul_pi]
  simp

theorem off_term (hn : 0 < n) (hx : x ∈ Icc (0:ℝ) n) (hm : x = a + m) (ha : a ∈ Ioo (0:ℝ) 1)
    (j : ℕ) (hj : j ∈ range (n+1)) :
    cardinalAbs n j (node n x) ≤ sin (π*a) * endPair n (fun v => |term n v|) x j := by
  have jle : (j:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have ne : node n x ≠ node n j := by
    intro h
    have b := inject hn h
    rcases le_or_gt j m with h|h
    · have c : (j:ℝ) ≤ m := by exact_mod_cast h
      linarith only [ha.1,b,c,hm]
    · have c : (m:ℝ)+1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt h
      linarith only [ha.2,b,c,hm]
  have hcos : cos (node n x) ≠ cos (node n j) :=
    fun e => ne (strictAntiOn_cos.injOn (scaled hn hx) (scaled hn ⟨Nat.cast_nonneg _,jle⟩) e)
  have hs := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos ha.1)
    ((mul_lt_mul_of_pos_left ha.2 pi_pos).trans_eq (mul_one π))
  have he : |sin ((n:ℝ)*node n x)| = sin (π*a) := by
    rw [frequency hn,hm,mul_add,mul_comm π (m:ℝ),sin_add_nat_mul_pi]
    simp [abs_mul,abs_pow,abs_of_pos hs]
  rw [cardinalAbs,if_neg ne,mul_div_assoc,abs_mul,he,mul_left_comm]
  have hr := resolution hn hcos
  rw [←neg_sub (cos (node n j)) (cos (node n x)),mul_neg,div_neg,abs_neg,hr]
  exact mul_le_mul_of_nonneg_left (paired hn x j) hs.le

theorem off_node (hn : 2 ≤ n) (hx : x ∈ Icc (0:ℝ) n) (hm : x = a + m) (ha : a ∈ Ioo (0:ℝ) 1) :
    ∑ j ∈ range (n+1), cardinalAbs n j (node n x) ≤ level n := by
  have h : 0<n := by omega
  have v := sum_le_sum (off_term h hx hm ha)
  let f := fun t => |term n t|
  have hp : ∀ x, f (x+2*n) = f x := fun x => congrArg abs (period h x)
  rw [←mul_sum,endpoints hp,hm,circle_rotate hp] at v
  have e : circle n f a = cSum n a :=
    circle_fold (period h) (odd_term n) (positive_term (n:=n)) ha
  rw [e] at v
  rw [hm]
  exact v.trans (cotangent_bound hn ha)

def lebesgue (n : ℕ) (θ : ℝ) := ∑ j ∈ range (n+1), cardinalAbs n j θ

/-- The pointwise sum including endpoint weights and all interpolation nodes. -/
theorem norm_bound (hn : 2 ≤ n) (ht : θ ∈ Icc (0:ℝ) π) {u : ℝ} (hu : 1 < u) (he : level n < u) :
    lebesgue n θ < u := by
  have h : 0<n := by omega
  let x := (n:ℝ)*θ/π
  have hx : x ∈ Icc (0:ℝ) n := by
    refine ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg _) ht.1) pi_pos.le,?_⟩
    exact (div_le_iff₀ pi_pos).mpr (mul_le_mul_of_nonneg_left ht.2 (Nat.cast_nonneg _))
  have r : θ = node n x := by unfold node x;field_simp
  let m := ⌊x⌋₊
  have p : (m:ℝ) ≤ x := Nat.floor_le hx.1
  have q : x < (m:ℝ)+1 := Nat.lt_floor_add_one x
  rw [lebesgue,r]
  rcases p.eq_or_lt with e|v
  · have hm : m ≤ n := by exact_mod_cast p.trans hx.2
    rwa [←e,at_node h hm]
  exact lt_of_le_of_lt (off_node hn hx (show x = (x-m) + m by ring)
    ⟨sub_pos.mpr v,by linarith only [q]⟩) he

theorem norm24 (ht : θ ∈ Icc (0:ℝ) π) : lebesgue 24 θ < 3.1 :=
  norm_bound (by decide) ht (by norm_num) level24

theorem norm55 (ht : θ ∈ Icc (0:ℝ) π) : lebesgue 55 θ < 3.6 :=
  norm_bound (by decide) ht (by norm_num) level55

theorem norm70 (ht : θ ∈ Icc (0:ℝ) π) : lebesgue 70 θ < 4 :=
  norm_bound (by decide) ht (by norm_num) level70

theorem norm110 (ht : θ ∈ Icc (0:ℝ) π) : lebesgue 110 θ < 4.1 :=
  norm_bound (by decide) ht (by norm_num) level110

theorem norm120 (ht : θ ∈ Icc (0:ℝ) π) : lebesgue 120 θ < 4.1 :=
  norm_bound (by decide) ht (by norm_num) level120

theorem norm240 (ht : θ ∈ Icc (0:ℝ) π) : lebesgue 240 θ < 4.6 :=
  norm_bound (by decide) ht (by norm_num) level240
end Wits.Gaussian.V14.Interpolation

end
end

-- V14NewGramSeries f59cb60f76cebd24d5cdd1cc7e8d383574a6e28698445070ba240ecb9dfe1ee3
section
open Set Real Finset
noncomputable section
namespace Wits.Gaussian.V14.Interpolation
set_option maxHeartbeats 5000000
set_option maxRecDepth 9000
variable {n : ℕ} {r h M : ℝ}

/-- Sum of the omitted analytic majorants, with the first omitted mode n+1. -/
def valueTail (M r : ℝ) (n : ℕ) := 4*M*∑' i : ℕ, (r⁻¹)^(n+1+i)
def diffTail (M r : ℝ) (n : ℕ) (h : ℝ) :=
  4*M*∑' i : ℕ, (((n:ℝ)+1+i)^2/h) * (r⁻¹)^(n+1+i)

theorem value_eq (hr : 1 < r) (M : ℝ) (n : ℕ) :
    valueTail M r n = 4*M / (r^n * (r-1)) := by
  have hp : 0 < r := by linarith
  have a := (hasSum_geometric_of_lt_one (inv_nonneg.mpr hp.le) (inv_lt_one_of_one_lt₀ hr)).mul_left
    ((r⁻¹)^(n+1))
  unfold valueTail
  simp_rw [pow_add _ (n+1)]
  rw [a.tsum_eq,pow_succ,inv_pow]
  have b : 1-r⁻¹ = (r-1)/r := by field_simp
  rw [b]
  have hu : 0 < r-1 := by linarith
  field_simp

private theorem growth (i : ℕ) (hn : 49 ≤ n) :
    ((n:ℝ)+1+↑(i+1))^2 ≤ (1.02:ℝ)^2*((n:ℝ)+1+i)^2 := by
  rw [←mul_pow]
  have h : (49:ℝ) ≤ n := by exact_mod_cast hn
  exact pow_le_pow_left₀ (by positivity) (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) i]) 2

theorem diff_le (hr : 1.0404 < r) (hm : 0 ≤ M) (hh : 0 < h) (hn : 49 ≤ n) :
    diffTail M r n h ≤ 4*M*((((n:ℝ)+1)^2/h)*(r⁻¹)^(n+1) * (1-1.0404/r)⁻¹) := by
  let g := fun i : ℕ => (((n:ℝ)+1+i)^2/h)*(r⁻¹)^(n+1+i)
  let c := (((n:ℝ)+1)^2/h)*(r⁻¹)^(n+1)
  have p : 0 < r := by linarith
  have b : 0 ≤ 1.0404/r := by positivity
  have u : 1.0404/r < 1 := (div_lt_one p).mpr hr
  have d (i : ℕ) : g (i+1) ≤ g i * (1.0404/r) := by
    unfold g
    rw [←Nat.add_assoc, pow_succ]
    refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (growth i hn) hh.le)
         (by positivity : 0 ≤ (r⁻¹)^(n+1+i)*r⁻¹)).trans ?_
    exact le_of_eq (by ring)
  have e (i : ℕ) : g i ≤ c * (1.0404/r)^i := by
    induction i with
    | zero => simp [g,c]
    | succ i ih =>
      rw [pow_succ,←mul_assoc]
      exact (d i).trans (mul_le_mul_of_nonneg_right ih b)
  have a := (hasSum_geometric_of_lt_one b u).mul_left c
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 4*M)
  exact le_trans (Summable.tsum_le_tsum e
    (Summable.of_nonneg_of_le (fun i => by positivity) e a.summable) a.summable) a.tsum_eq.le

theorem remainder15_110 : valueTail 1e15 2.4 110 < 1e-25 := by
  rw [value_eq (by norm_num : (1:ℝ)<2.4)]
  norm_num

theorem remainder15_240 : valueTail 1e15 1.9 240 < 1e-25 := by
  rw [value_eq (by norm_num : (1:ℝ)<1.9)]
  norm_num

theorem remainder15_70 : valueTail 1e15 5 70 < 2e-34 := by
  rw [value_eq (by norm_num : (1:ℝ)<5)]
  norm_num

theorem remainder15_128 : valueTail 1e15 1.9 128 < 1e-18 := by
  rw [value_eq (by norm_num : (1:ℝ)<1.9)]
  norm_num

theorem remainder5_55 : valueTail 1e5 2.4 55 < 1e-13 := by
  rw [value_eq (by norm_num : (1:ℝ)<2.4)]
  norm_num

theorem remainder5_120 : valueTail 1e5 1.9 120 < 1e-13 := by
  rw [value_eq (by norm_num : (1:ℝ)<1.9)]
  norm_num

theorem remainder5_70 : valueTail 1e5 5 70 < 1e-13 := by
  rw [value_eq (by norm_num : (1:ℝ)<5)]
  norm_num

theorem remainder5_24 : valueTail 1e5 5.8 24 < 1e-13 := by
  rw [value_eq (by norm_num : (1:ℝ)<5.8)]
  norm_num

theorem diff110 : diffTail 1e15 2.4 110 0.04375 < 1e-19 := by
  refine lt_of_le_of_lt (diff_le (by norm_num) (by norm_num) (by norm_num) (by decide)) ?_
  norm_num

theorem diff70 : diffTail 1e15 5 70 0.004 < 1e-19 := by
  refine lt_of_le_of_lt (diff_le (by norm_num) (by norm_num) (by norm_num) (by decide)) ?_
  norm_num

theorem diff128 : diffTail 1e15 1.9 128 0.10 < 1e-13 := by
  refine lt_of_le_of_lt (diff_le (by norm_num) (by norm_num) (by norm_num) (by decide)) ?_
  norm_num
end Wits.Gaussian.V14.Interpolation

end
end

-- V14NewGramPropagate 51b4872472aeef17f189cf5bf38988c8c6402ce2904ece9d42a3e236dd829d77
section
open Set Real Finset
noncomputable section
namespace Wits.Gaussian.V14.Interpolation
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000
variable {n : ℕ} {θ L E δ M r : ℝ}

/-- Signed Lobatto interpolant, including its exact values at the nodes. -/
def cardinal (n j : ℕ) (θ : ℝ) : ℝ :=
  if θ = node n j then 1
  else (-1:ℝ)^(j+1) * weight n j *
    (sin ((n:ℝ)*θ) * sin θ / (n * (cos θ - cos (node n j))))
def interp (n : ℕ) (f : ℝ → ℝ) (θ : ℝ) : ℝ :=
  ∑ j ∈ range (n+1), cardinal n j θ * f (node n j)

theorem magnitude (n j : ℕ) (θ : ℝ) : |cardinal n j θ| = cardinalAbs n j θ := by
  unfold cardinal cardinalAbs
  split
  · exact abs_one
  have p : 0 ≤ weight n j := by unfold weight;split <;> norm_num
  simp [abs_mul,abs_pow,abs_of_nonneg p]

theorem interpolate_node (hn : 0 < n) {i : ℕ} (hi : i ≤ n) (f : ℝ → ℝ) :
    interp n f (node n i) = f (node n i) := by
  unfold interp
  rw [sum_eq_single_of_mem i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))]
  · simp [cardinal]
  intro j _ hj
  have e : node n i ≠ node n j := by
    unfold node
    intro he
    have np : (n:ℝ) ≠ 0 := by positivity
    rw [div_eq_div_iff np np] at he
    have q : (i:ℝ) = j := mul_left_cancel₀ pi_pos.ne' (mul_right_cancel₀ np he)
    exact hj (Nat.cast_injective q.symm)
  have b : (n:ℝ)*node n i = (i:ℝ)*π := by unfold node;field_simp
  rw [cardinal,if_neg e,b,Real.sin_nat_mul_pi]
  simp

theorem interpolation_le (hn : lebesgue n θ < L) (hd : 0 ≤ δ) (f : ℝ → ℝ)
    (hv : ∀ j : ℕ, j ≤ n → |f (node n j)| ≤ δ) : |interp n f θ| ≤ L*δ := by
  apply le_trans _ (mul_le_mul_of_nonneg_right hn.le hd)
  rw [lebesgue,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [abs_mul,magnitude]
  exact mul_le_mul_of_nonneg_left (hv i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
    (by rw [←magnitude]; exact abs_nonneg _)

/-- The finite sampling error, analytic tail, and truncation are charged separately. -/
theorem transfer {f : ℝ → ℝ} {w z : ℝ} (hn : lebesgue n θ < L)
    (hd : 0 ≤ δ) (hv : ∀ j : ℕ, j ≤ n → |f (node n j)| ≤ δ)
    (ha : |f θ - interp n f θ| ≤ E) (ht : |w - f θ| ≤ z) :
    |w| ≤ L*δ+E+z := by
  have e := interpolation_le hn hd f hv
  have p := abs_le.mp e
  have q := abs_le.mp ha
  have s := abs_le.mp ht
  apply abs_le.mpr
  constructor <;> linarith only [p.1,p.2,q.1,q.2,s.1,s.2]

theorem measured {y b D ε : ℝ} (hb : 0 ≤ b) (hy : y^2 ≤ b^2)
    (h : |D-y| ≤ ε) : D^2 ≤ (b+ε)^2 := by
  have e : |y| ≤ b := by nlinarith [sq_abs y,abs_nonneg y]
  have f := abs_le.mp h
  obtain ⟨l,u⟩ := abs_le.mp e
  have g : |D| ≤ b+ε := abs_le.mpr ⟨by linarith [f.1],by linarith [f.2]⟩
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) g 2

theorem squared_transfer {f g : ℝ → ℝ} {w z b v ε u : ℝ}
    (hn : lebesgue n θ < L) (hb : 0 ≤ b)
    (hv : ∀ j : ℕ, j ≤ n → ∃ y : ℝ, y^2 ≤ v ∧ |g (node n j)-y| ≤ ε)
    (hb2 : v ≤ b^2)
    (hf : ∀ j : ℕ, j ≤ n → f (node n j) = g (node n j)^2)
    (ha : |f θ - interp n f θ| ≤ E) (ht : |w^2 - f θ| ≤ z)
    (hu : L*(b+ε)^2 + E + z < u^2) (hp : 0 ≤ u) : |w| < u := by
  have e : ∀ j : ℕ, j ≤ n → |f (node n j)| ≤ (b+ε)^2 := by
    intro j hj
    obtain ⟨y,q,s⟩ := hv j hj
    rw [hf j hj,abs_of_nonneg (sq_nonneg _)]
    exact measured hb (q.trans hb2) s
  have t := (transfer hn (sq_nonneg _) e ha ht).trans_lt hu
  rw [abs_of_nonneg (sq_nonneg _)] at t
  nlinarith only [t,hp,sq_abs w]

end Wits.Gaussian.V14.Interpolation

end
end

-- V14NewGramStrip bf48b56a20d9d7909e2f7fad0aa8d5d15a630089cad13dbab9101637ab3f9721
section
open Set Real Finset
noncomputable section
namespace Wits.Gaussian.V14.Interpolation
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000
variable {n : ℕ} {r t z w L : ℝ}

structure TensorErrors (n : ℕ) (r t z w : ℝ) (g : ℝ → ℝ → ℝ) : Prop where
  measured : ∀ j : ℕ, j ≤ n → ∀ k : ℕ, k ≤ 24 →
    ∃ y : ℝ, |y| ≤ 2.1e-12 ∧ |g (node n j) (node 24 k)-y| ≤ 3e-13
  cells : ∀ j : ℕ, j ≤ n →
    |g (node n j) z - interp 24 (g (node n j)) z| ≤ valueTail 1e5 5.8 24
  phase : |g t z - interp n (fun s => g s z) t| ≤ valueTail 1e5 r n
  omitted : |w-g t z| ≤ 1e-30

theorem tensor_bound {g : ℝ → ℝ → ℝ}
    (h : TensorErrors n r t z w g) (hz : z ∈ Icc (0:ℝ) π)
    (hn : lebesgue n t < L) (hl : L ≤ 4.1) (he : valueTail 1e5 r n < 1e-13) :
    |w| < 5e-11 := by
  have c (j : ℕ) (hj : j ≤ n) : |g (node n j) z| ≤ 3.1*(2.1e-12+3e-13)+1e-13 := by
    have b (k : ℕ) (hk : k ≤ 24) : |g (node n j) (node 24 k)| ≤ 2.1e-12+3e-13 := by
      obtain ⟨y,hy,e⟩ := h.measured j hj k hk
      obtain ⟨a,b⟩ := abs_le.mp e
      obtain ⟨u,v⟩ := abs_le.mp hy
      apply abs_le.mpr
      constructor <;> linarith only [a,b,u,v]
    have e := transfer (norm24 hz) (by norm_num) b
      ((h.cells j hj).trans remainder5_24.le)
      (show |g (node n j) z - g (node n j) z| ≤ 0 by simp)
    rwa [add_zero] at e
  have h' := transfer (f:=fun s => g s z) hn (by norm_num) c (h.phase.trans he.le) h.omitted
  linarith only [h',hl]

theorem strip_twelve {g : ℝ → ℝ → ℝ}
    (h : TensorErrors 55 2.4 t z w g) (ht : t ∈ Icc (0:ℝ) π) (hz : z ∈ Icc (0:ℝ) π) :
    |w| < 5e-11 :=
  tensor_bound h hz (norm55 ht) (by norm_num) remainder5_55

theorem strip_wide {g : ℝ → ℝ → ℝ}
    (h : TensorErrors 120 1.9 t z w g) (ht : t ∈ Icc (0:ℝ) π) (hz : z ∈ Icc (0:ℝ) π) :
    |w| < 5e-11 :=
  tensor_bound h hz (norm120 ht) (by norm_num) remainder5_120

theorem strip_local {g : ℝ → ℝ → ℝ}
    (h : TensorErrors 70 5 t z w g) (ht : t ∈ Icc (0:ℝ) π) (hz : z ∈ Icc (0:ℝ) π) :
    |w| < 5e-11 :=
  tensor_bound h hz (norm70 ht) (by norm_num) remainder5_70

end Wits.Gaussian.V14.Interpolation

end
end

-- V14NewGramDirichlet c0bd25f199269c0af212ce793a00e59ae331c3b98db86a5033c2fc2397d192d2
section
open Set Real Finset
noncomputable section
namespace Wits.Gaussian.V14.Interpolation
set_option maxHeartbeats 5200000
set_option maxRecDepth 8000
variable {n j : ℕ} {u θ : ℝ}

/-- The cosine kernel, the mean of two successive Dirichlet kernels divided by two. -/
def wave (n : ℕ) (u : ℝ) := (∑ i ∈ range n, cos (i*u)) + (cos (n*u)-1)/2

theorem telescope (n : ℕ) (u : ℝ) :
    2 * wave n u * sin (u/2) = cos (u/2)*sin (n*u) := by
  induction n with
  | zero => simp [wave]
  | succ n ih =>
    have e : wave (n+1) u = wave n u+(cos (n*u)+cos (((n:ℝ)+1)*u))/2 := by
      rw [wave,wave,sum_range_succ,Nat.cast_succ]
      ring
    have z (a b : ℝ) : cos b*sin (a+b)-cos b*sin (a-b) =
        (cos (a+b)+cos (a-b))*sin b := by
      rw [sin_add,sin_sub,cos_add,cos_sub]
      ring
    have b := z (n*u+u/2) (u/2)
    rw [show (n:ℝ)*u+u/2+u/2 = (n+1:ℝ)*u by ring, add_sub_cancel_right] at b
    rw [e,Nat.cast_succ]
    linarith only [b,ih]

theorem wave_eq (n : ℕ) (h : sin (u/2) ≠ 0) :
    wave n u = cot (u/2)*sin (n*u)/2 := by
  rw [cot_eq_cos_div_sin]
  grind only [telescope n u]

theorem wave_zero (n : ℕ) : wave n 0 = n := by simp [wave]

theorem wave_two_pi (n : ℕ) : wave n (2*π) = n := by
  simp [wave,cos_nat_mul_two_pi]

theorem node_angle (hn : 0 < n) (hj : j ≤ n) : node n j ∈ Icc (0:ℝ) π := by
  have q : (j:ℝ) ≤ n := by exact_mod_cast hj
  unfold node
  exact ⟨by positivity,(div_le_iff₀ (by positivity : (0:ℝ)<n)).mpr
    (mul_le_mul_of_nonneg_left q pi_pos.le)⟩

theorem node_scale (hn : 0 < n) (j : ℕ) : n * node n j = (j:ℝ)*π := by
  unfold node
  field_simp

theorem wave_at (hn : 0 < n) (hj : j ≤ n) :
    weight n j*(wave n (node n j+node n j)+wave n (node n j-node n j))/n = 1 := by
  rw [sub_self,wave_zero]
  rcases eq_or_ne j 0 with h|hp
  · subst j
    rw [show node n (0:ℕ) = 0 by simp [node],zero_add,wave_zero]
    simp only [weight,if_pos (Or.inl rfl)]
    field_simp; (ring_nf; simp)
  rcases hj.eq_or_lt with h|h
  · subst j
    rw [show node n n = π by unfold node;field_simp,←two_mul,wave_two_pi]
    simp only [weight,if_pos (Or.inr rfl)]
    field_simp; grind
  have pos : 0 < node n j := by have := Nat.pos_of_ne_zero hp;unfold node;positivity
  have lt : node n j < π := (div_lt_iff₀ (by positivity : (0:ℝ)<n)).mpr
    (mul_lt_mul_of_pos_left (by exact_mod_cast h) pi_pos)
  have p : sin ((node n j+node n j)/2) ≠ 0 := by
    rw [add_self_div_two]
    exact (sin_pos_of_pos_of_lt_pi pos lt).ne'
  rw [wave_eq n p,mul_add (n:ℝ),node_scale hn,←add_mul,←Nat.cast_add,Real.sin_nat_mul_pi]
  simp [weight,hp,h.ne,show (n:ℝ) ≠ 0 by positivity]

theorem wave_sides (hn : 0 < n) (hj : j ≤ n) (ht : θ ∈ Icc (0:ℝ) π)
    (hne : θ ≠ node n j) :
    wave n (θ+node n j) + wave n (θ-node n j) =
      (-1:ℝ)^(j+1)*(sin (n*θ)*sin θ/(cos θ-cos (node n j))) := by
  let v := node n j
  let a := (θ+v)/2
  let b := (θ-v)/2
  have he : a+b = θ := by unfold a b;ring
  have hd : a-b = v := by unfold a b;ring
  have q : cos θ ≠ cos v := fun e => hne (strictAntiOn_cos.injOn ht (node_angle hn hj) e)
  have qq : cos (a+b) ≠ cos (a-b) := by rwa [he,hd]
  have e := split_sine qq
  rw [he,hd] at e
  rw [cos_add,cos_sub] at qq
  have pa : sin a ≠ 0 := by intro h;apply qq;rw [h];ring
  have pb : sin b ≠ 0 := by intro h;apply qq;rw [h];ring
  have r : (n:ℝ)*v = (j:ℝ)*π := node_scale hn j
  change wave n (θ+v) + wave n (θ-v) = (-1:ℝ)^(j+1)*(sin (n*θ)*sin θ/(cos θ-cos v))
  rw [wave_eq n (u:=θ+v) pa,wave_eq n (u:=θ-v) pb,
    mul_add,mul_sub,r,Real.sin_add_nat_mul_pi,Real.sin_sub_nat_mul_pi,
    mul_div_assoc (sin (n*θ)) (sin θ),←neg_sub (cos v) (cos θ),div_neg,e,pow_succ]
  unfold a b
  ring

end Wits.Gaussian.V14.Interpolation

end
end

-- V14NewGramReproduce bcf031a001aef0a656dc9336bad09375332892bffbd0ebb2ec6d6a2b31b0892d
section
open Set Real Finset
noncomputable section
namespace Wits.Gaussian.V14.Interpolation
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
variable {n j k : ℕ} {θ u : ℝ}

theorem endpoints_sum (hn : 0 < n) (u : ℝ) :
    wave n u = ∑ i ∈ range (n+1), weight n i * cos (i*u) := by
  rw [wave,sum_range_succ]
  have r : (∑ i ∈ range n, weight n i * cos (i*u)) =
      (∑ i ∈ range n, cos (i*u)) - 1/2 := by
    have a : (∑ i ∈ range n, (cos (i*u)-weight n i * cos (i*u))) = 1/2 := by
      rw [sum_eq_single_of_mem 0 (Finset.mem_range.mpr hn)]
      · norm_num [weight]
      intro i hi e
      simp [weight,e,(Finset.mem_range.mp hi).ne]
    rw [sum_sub_distrib] at a
    linarith only [a]
  rw [r,show weight n n = 1/2 by simp [weight]]
  ring

theorem cardinal_wave (hn : 0 < n) (hj : j ≤ n) (ht : θ ∈ Icc (0:ℝ) π) :
    cardinal n j θ = weight n j * (wave n (θ+node n j) + wave n (θ-node n j))/n := by
  rw [cardinal]
  split
  next h => rw [h,wave_at hn hj]
  next h =>
    rw [wave_sides hn hj ht h,←div_div]
    ring

theorem representation (hn : 0 < n) (hj : j ≤ n) (ht : θ ∈ Icc (0:ℝ) π) :
    cardinal n j θ =
    ∑ i ∈ range (n+1), 2*weight n j*weight n i/n * cos (i*θ) * cos (i*node n j) := by
  rw [cardinal_wave hn hj ht,endpoints_sum hn,endpoints_sum hn,←sum_add_distrib,
    mul_sum,div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_add (i:ℝ),mul_sub (i:ℝ),cos_add,cos_sub]
  ring

theorem transpose_angle (n i j : ℕ) : i*node n j = j*node n i := by
  unfold node
  ring

theorem exact_mode (hn : 0 < n) (hk : k ≤ n) (ht : θ ∈ Icc (0:ℝ) π) :
    interp n (fun u => cos (k*u)) θ = cos (k*θ) := by
  let t : ℕ → ℕ → ℝ := fun j i => 2*weight n j*weight n i/n * cos (i*θ) *
    cos (i*node n j) * cos (k*node n j)
  have a : interp n (fun u => cos (k*u)) θ =
      ∑ j ∈ range (n+1), ∑ i ∈ range (n+1), t j i := by
    refine sum_congr rfl fun j hj => ?_
    rw [representation hn (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) ht,sum_mul]
  have b (i : ℕ) (hi : i ∈ range (n+1)) :
      (∑ j ∈ range (n+1), t j i) = cos (i*θ) * cardinal n i (node n k) := by
    rw [representation hn (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) (node_angle hn hk),mul_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold t
    rw [transpose_angle n i j,transpose_angle n k j]
    ring
  rw [a,sum_comm,sum_congr rfl b,sum_eq_single_of_mem k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))]
  · simp [cardinal]
  intro i _ h
  have ne : node n k ≠ node n i := by
    intro e
    have b := congrArg (fun w : ℝ => (n:ℝ)*w) e
    try dsimp at b
    rw [node_scale hn,node_scale hn] at b
    exact h (Nat.cast_injective (mul_right_cancel₀ pi_pos.ne' b.symm))
  rw [cardinal,if_neg ne,node_scale hn,Real.sin_nat_mul_pi]
  simp

end Wits.Gaussian.V14.Interpolation

end
end

-- V14NewGramAlias 054b668ca2ec7bac5d360bb89ba6cc2c6aa7232ebebfc095da2cb3194c5839cf
section
open Set Real Finset Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Interpolation
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000
variable {n j k : ℕ} {θ : ℝ}

def mode (k : ℕ) (u : ℝ) : ℝ := cos (k*u)
theorem aliases (hn : 0 < n) (k : ℕ) :
    ∃ m ≤ n, ∀ i : ℕ, mode k (node n i) = mode m (node n i) := by
  let l := k % (2*n)
  let q := k / (2*n)
  have h : k = l + 2*n*q := (Nat.mod_add_div k (2*n)).symm
  have b : l < 2*n := Nat.mod_lt _ (by omega)
  have e (i : ℕ) : mode k (node n i) = mode l (node n i) := by
    have e' : (k:ℝ) = l + 2*(n:ℝ)*q := by exact_mod_cast h
    have a : (k:ℝ)*node n i = l*node n i + ↑(q*i)*(2*π) := by
      rw [e',Nat.cast_mul]
      linarith only [congrArg (fun t : ℝ => 2*q*t) (node_scale hn i)]
    rw [mode,mode,a,cos_add_nat_mul_two_pi]
  by_cases hl : l ≤ n
  · exact ⟨l,hl,e⟩
  refine ⟨2*n-l,by omega,?_⟩
  intro i
  have a : (↑(2*n-l):ℝ)*node n i = i*(2*π) - l*node n i := by
    rw [Nat.cast_sub b.le]
    push_cast
    linarith only [node_scale hn i]
  rw [e,mode,mode,a,cos_nat_mul_two_pi_sub]

theorem repro_alias (hn : 0 < n) (ht : θ ∈ Icc (0:ℝ) π) (k : ℕ) :
    |interp n (mode k) θ| ≤ 1 := by
  obtain ⟨m,hm,e⟩ := aliases hn k
  have h : interp n (mode k) θ = interp n (mode m) θ :=
    sum_congr rfl (fun i _ => by rw [e])
  rw [h]
  unfold mode
  rw [exact_mode hn hm ht]
  exact abs_cos_le_one _

theorem mode_error (hn : 0 < n) (ht : θ ∈ Icc (0:ℝ) π) (k : ℕ) :
    |mode k θ - interp n (mode k) θ| ≤ 2 := by
  exact (abs_sub _ _).trans ((add_le_add (abs_cos_le_one _) (repro_alias hn ht k)).trans
    (by norm_num))

theorem partial_error (hn : 0 < n) (ht : θ ∈ Icc (0:ℝ) π) {M r : ℝ} (hp : 0 ≤ M)
    (hr : 1 < r) {a : ℕ → ℝ} (ha : ∀ i, |a i| ≤ 2*M*(r⁻¹)^i) (l : ℕ) :
    |∑ k ∈ range (n+1+l), a k*(mode k θ-interp n (mode k) θ)| ≤ valueTail M r n := by
  have low : ∑ k ∈ range (n+1), a k*(mode k θ-interp n (mode k) θ) = 0 := by
    apply sum_eq_zero
    intro k hk
    have hl := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    unfold mode
    rw [exact_mode hn hl ht,sub_self,mul_zero]
  rw [sum_range_add,low,zero_add]
  have rp : 0 < r := by linarith
  have g : Summable (fun i : ℕ => (r⁻¹)^(n+1+i)) := by
    simp_rw [pow_add _ (n+1)]
    exact (hasSum_geometric_of_lt_one (inv_nonneg.mpr rp.le)
      (inv_lt_one_of_one_lt₀ hr)).summable.mul_left _
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (g.sum_le_tsum (range l) (fun i _ => by positivity))
      (show 0 ≤ 4*M by positivity)))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul]
  apply le_trans (mul_le_mul (ha _) (mode_error hn ht _) (abs_nonneg _) (by positivity))
  exact le_of_eq (by ring)

end Wits.Gaussian.V14.Interpolation

end
end

-- V14NewGramAnalytic 72fb85c719cb934d022baed64369b9ab0827a8e069795c94c8062a1c9dd07525
section
open Set Real Finset Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Interpolation
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000
variable {n : ℕ} {M r θ : ℝ} {f : ℝ → ℝ}

/-- Cosine coefficients after the Joukowski substitution. The geometric
    envelope is a separate obligation from convergence to the function. -/
def Expansion (M r : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ a : ℕ → ℝ, (∀ k, |a k| ≤ 2*M*(r⁻¹)^k) ∧
    ∀ t ∈ Icc (0:ℝ) π, HasSum (fun k => a k * mode k t) (f t)

theorem error_from_modes (hn : 0<n) (ht : θ ∈ Icc (0:ℝ) π)
    (hp : 0 ≤ M) (hr : 1<r) (h : Expansion M r f) :
    |f θ - interp n f θ| ≤ valueTail M r n := by
  obtain ⟨a,ha,hs⟩ := h
  let g (l : ℕ) (t : ℝ) := ∑ k ∈ range (n+1+l), a k * mode k t
  have conv (t : ℝ) (b : t ∈ Icc (0:ℝ) π) : Tendsto (fun l => g l t) atTop (𝓝 (f t)) :=
    (hs t b).tendsto_sum_nat.comp
      (tendsto_atTop_mono (f:=fun l : ℕ => l) (g:=fun l => n+1+l)
        (fun l => by change l ≤ n+1+l; omega) tendsto_id)
  have e : Tendsto (fun l => interp n (g l) θ) atTop (𝓝 (interp n f θ)) := by
    unfold interp
    refine tendsto_finsetSum _ fun j hj => ?_
    exact (conv _ (node_angle hn (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))).const_mul _
  have he (l : ℕ) : g l θ - interp n (g l) θ =
      ∑ k ∈ range (n+1+l), a k*(mode k θ-interp n (mode k) θ) := by
    simp only [g,interp,mul_sub,sum_sub_distrib,mul_sum]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
    ring
  exact le_of_tendsto' ((conv θ ht).sub e).abs (fun l => by
    change |g l θ - interp n (g l) θ| ≤ _
    rw [he];exact partial_error hn ht hp hr ha l)

end Wits.Gaussian.V14.Interpolation

end
end

-- V14NewGramNarrow 443f6532d20ea3eea38694841097412b6b4e297e7c7c02ed332bd0e5a01a3d92
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell
open Central Parameters Rows Rows.Thirteen Local13 Interpolation
set_option maxHeartbeats 8500000
set_option maxRecDepth 20000
set_option Elab.async false
variable {p : Parameters} {θ : ℝ}

def phasePoint (s : ℝ) := phase + 0.004 * Real.cos s
def inCell (i : Cell) (q θ z : ℝ) :=
  (refcut θ i.castSucc + refcut θ i.succ + (refcut θ i.succ-refcut θ i.castSucc) * q * Real.cos z)/2
def jumpEnergy (p : Parameters) (θ : ℝ) :=
  Weighted.normSq p θ (difference p θ (refcut θ) 0)

theorem phase_coordinate (hθ : |θ-phase| ≤ 0.002) :
    ∃ s ∈ Icc (0:ℝ) Real.pi, θ = phasePoint s := by
  have b : |(θ-phase)/0.004| ≤ 1 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<0.004),div_le_iff₀ (by norm_num : (0:ℝ)<0.004)]
    linarith only [hθ]
  obtain ⟨l,u⟩ := abs_le.mp b
  refine ⟨Real.arccos ((θ-phase)/0.004),⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩,?_⟩
  rw [phasePoint,Real.cos_arccos l u]
  ring

theorem cell_coordinate (hθ : |θ-phase| ≤ 0.002) {q : ℝ} (hq : 1.14 ≤ q)
    (i : Cell) (x : ℝ) (hx : x ∈ enlarged θ i) :
    ∃ z ∈ Icc (0:ℝ) Real.pi, x = inCell i q θ z := by
  let a := refcut θ i.castSucc
  let b := refcut θ i.succ
  have l : a-0.45 ≤ x := hx.1
  have u : x ≤ b+0.45 := hx.2
  have hw : 6.58 < b-a := nominal_width (small_argument (hθ.trans (by norm_num))) i
  have p : 0 < (b-a)*q := mul_pos (by linarith) (by linarith)
  have v := mul_le_mul_of_nonneg_left hq (show 0 ≤ b-a by linarith)
  let y := (2*x-a-b)/((b-a)*q)
  have yl : -1 ≤ y := (le_div_iff₀ p).mpr (by linarith only [l,hw,v])
  have yu : y ≤ 1 := (div_le_iff₀ p).mpr (by linarith only [u,hw,v])
  refine ⟨Real.arccos y,⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩,?_⟩
  change x = (a+b+(b-a)*q*Real.cos (Real.arccos y))/2
  rw [Real.cos_arccos yl yu,show (b-a)*q*y = 2*x-a-b by exact mul_div_cancel₀ _ p.ne']
  ring

/-- The measured input is an enclosure at each one of 71 phase nodes,
    apart from the uniform truncation cost. -/
structure SquareInput (a : ℝ → ℝ) (v : ℝ) (f : ℝ → ℝ) : Prop where
  series : Expansion 1e15 5 f
  nodes : ∀ j : ℕ, j ≤ 70 → ∃ y : ℝ, y^2 ≤ v ∧ |f (node 70 j)-y^2| ≤ 3e-33
  tail : ∀ t ∈ Icc (0:ℝ) Real.pi, |a (phasePoint t)-f t| ≤ 1e-33

theorem SquareInput.estimate {a f : ℝ → ℝ} {v : ℝ} (d : SquareInput a v f)
    (hv : v ≤ 3e-30) {t : ℝ} (ht : t ∈ Icc (0:ℝ) Real.pi) :
    a (phasePoint t) < (1e-14:ℝ)^2 := by
  have h (j : ℕ) (hj : j ≤ 70) : |f (node 70 j)| ≤ 3e-30+3e-33 := by
    obtain ⟨y,hy,he⟩ := d.nodes j hj
    obtain ⟨l,u⟩ := abs_le.mp he
    apply abs_le.mpr
    constructor <;> linarith only [l,u,hy,hv,sq_nonneg y]
  have e := transfer (norm70 ht) (by norm_num) h
    ((error_from_modes (by decide : 0<70) ht (by norm_num) (by norm_num) d.series).trans
      remainder15_70.le) (d.tail t ht)
  exact (le_abs_self _).trans_lt (e.trans_lt (by norm_num))

structure StripInput (p : Parameters) (q : ℝ) (i : Cell) (g : ℝ → ℝ → ℝ) : Prop where
  phaseSeries : ∀ z ∈ Icc (0:ℝ) Real.pi, Expansion 1e5 5 (fun t => g t z)
  cellSeries : ∀ j : ℕ, j ≤ 70 → Expansion 1e5 5.8 (g (node 70 j))
  measured : ∀ j : ℕ, j ≤ 70 → ∀ k : ℕ, k ≤ 24 →
    ∃ y : ℝ, |y| ≤ 1.2e-12 ∧ |g (node 70 j) (node 24 k)-y| ≤ 3e-13
  tail : ∀ t ∈ Icc (0:ℝ) Real.pi, ∀ z ∈ Icc (0:ℝ) Real.pi,
    |originalG p (phasePoint t) i (inCell i q (phasePoint t) z)-g t z| ≤ 1e-30

theorem nominal_by_sampling {f h : ℝ → ℝ} {q : ℝ} (hq : 1.14 ≤ q)
    (hf : SquareInput (originalEnergy p) 3e-30 f)
    (hh : SquareInput (jumpEnergy p) 1.5e-31 h)
    (hg : ∀ i : Cell, ∃ g, StripInput p q i g) (hθ : |θ-phase| ≤ 0.002) :
    NominalTests p θ := by
  obtain ⟨t,ht,rfl⟩ := phase_coordinate hθ
  refine ⟨hf.estimate le_rfl ht,hh.estimate (by norm_num) ht,?_⟩
  intro i x hx
  obtain ⟨g,hi⟩ := hg i
  obtain ⟨z,hz,rfl⟩ := cell_coordinate hθ hq i x hx
  refine strip_local (g:=g) ⟨?_,?_,?_,hi.tail t ht z hz⟩ ht hz
  · intro j hj k hk
    obtain ⟨y,b,c⟩ := hi.measured j hj k hk
    exact ⟨y,b.trans (by norm_num),c⟩
  · exact fun j hj => error_from_modes (by decide) hz (by norm_num) (by norm_num) (hi.cellSeries j hj)
  · exact error_from_modes (by decide) ht (by norm_num) (by norm_num) (hi.phaseSeries z hz)

end Wits.Gaussian.V14.Outer.Debit.Common.Shell

end
end

-- V14NewGramAnnulus 1a12ef5a19d3be0359ced4de1d08eb56fa26af883892a85b0ebcafda7d8cd8e0
section
open Set Filter Topology MeasureTheory Real
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Fourier
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
set_option Elab.async false
variable {r M : ℝ} {G : ℂ → ℂ}

local instance circlePeriod : Fact (0 < 2 * π) := ⟨by positivity⟩

def Lift (G : ℂ → ℂ) (n : ℕ) (z : ℂ) := (z⁻¹)^n * G z
def kernel (G : ℂ → ℂ) (n : ℕ) (z : ℂ) := (z-0)⁻¹ • Lift G n z

structure OnRing (G : ℂ → ℂ) (M r : ℝ) : Prop where
  radius : 1 < r
  regular : ∀ z : ℂ, ‖z‖ ∈ Icc 1 r → DifferentiableAt ℂ G z
  size : ∀ z : ℂ, ‖z‖ = r → ‖G z‖ ≤ M

theorem shift (h : OnRing G M r) (n : ℕ) :
    circleIntegral (kernel G n) 0 r = circleIntegral (kernel G n) 0 1 := by
  have d (z : ℂ) (hz : ‖z‖ ∈ Icc 1 r) : DifferentiableAt ℂ (Lift G n) z := by
    have hn : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le one_pos hz.1)
    exact (((differentiableAt_fun_id (𝕜:=ℂ) (x:=z)).inv hn).pow n).mul (h.regular z hz)
  refine Complex.circleIntegral_sub_center_inv_smul_eq_of_differentiable_on_annulus_off_countable
    (c:=0) (f:=Lift G n) one_pos h.radius.le countable_empty ?_ ?_
  · intro z hz
    simp only [mem_diff,Metric.mem_closedBall,Metric.mem_ball,dist_zero_right,not_lt] at hz
    exact (d z ⟨hz.2,hz.1⟩).continuousAt.continuousWithinAt
  intro z hz
  have u := hz.1
  simp only [mem_diff,Metric.mem_closedBall,Metric.mem_ball,dist_zero_right,not_le] at u
  exact d z ⟨u.2.le,u.1.le⟩

theorem outer (h : OnRing G M r) (n : ℕ) :
    ‖circleIntegral (kernel G n) 0 1‖ ≤ 2 * π * (M * (r⁻¹)^n) := by
  have hr := one_pos.trans h.radius
  rw [←shift h n]
  have e : 2 * π * (M * (r⁻¹)^n) = 2 * π * r * (r⁻¹ * ((r⁻¹)^n * M)) := by
    rw [←mul_assoc (2*π*r) r⁻¹, mul_assoc (2*π) r r⁻¹, mul_inv_cancel₀ hr.ne',mul_one]
    ring
  rw [e]
  refine circleIntegral.norm_integral_le_of_norm_le_const hr.le (fun z hz => ?_)
  rw [Metric.mem_sphere,dist_zero_right] at hz
  rw [kernel,sub_zero,norm_smul,Lift,norm_mul,norm_pow,norm_inv,hz]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h.size z hz) (by positivity)) (by positivity)

abbrev Loop := AddCircle (2*π)

theorem phase_eval (k : ℤ) (x : ℝ) :
    fourier k (x : Loop) = Complex.exp ((k:ℂ) * ((x:ℂ)*Complex.I)) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  have hp : (π:ℂ) ≠ 0 := by exact_mod_cast pi_pos.ne'
  field_simp

theorem unit_eval (t : ℝ) : fourier 1 (t : Loop) = circleMap 0 1 t := by
  rw [phase_eval,circleMap_zero]
  simp

theorem mode_eval (k : ℕ) (t : ℝ) :
    fourier (-(k:ℤ)) (t : Loop) = ((circleMap 0 1 t)⁻¹)^k := by
  rw [phase_eval,Int.cast_neg,Int.cast_natCast,neg_mul,Complex.exp_neg,
    Complex.exp_nat_mul,circleMap_zero,Complex.ofReal_one,one_mul,inv_pow]

end Wits.Gaussian.V14.Interpolation.Fourier

end
end

-- V14NewGramCoefficient 989e63e05c34ceb7522b1b58d8792862a86feb2aa38fa202edc7ee64e9289354
section
open Set Filter Topology MeasureTheory Real
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Fourier
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
set_option Elab.async false
variable {r M : ℝ} {G : ℂ → ℂ}
attribute [local instance] circlePeriod

theorem unit_norm (x : Loop) : ‖fourier 1 x‖ = 1 := by
  rw [fourier_one]
  exact Circle.norm_coe _

def trace (h : OnRing G M r) : C(Loop, ℂ) where
  toFun := fun x => G (fourier 1 x)
  continuous_toFun := by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply ContinuousAt.comp (f:=fun x : Loop => fourier 1 x)
    · exact (h.regular _ (by rw [unit_norm];exact ⟨le_rfl,h.radius.le⟩)).continuousAt
    exact (fourier 1).continuous.continuousAt

theorem trace_eval (h : OnRing G M r) (x : ℝ) :
    trace h (x : Loop) = G (circleMap 0 1 x) := by
  change G _ = _
  rw [unit_eval]

theorem at_unit (h : OnRing G M r) (n : ℕ) :
    circleIntegral (kernel G n) 0 1 =
      Complex.I * ((2 * π : ℝ) : ℂ) * fourierCoeff (trace h) n := by
  rw [fourierCoeff_eq_intervalIntegral _ _ 0,zero_add,circleIntegral]
  have e (t : ℝ) :
      deriv (circleMap 0 1) t • kernel G n (circleMap 0 1 t) =
      Complex.I * (fourier (-(n:ℤ)) (t : Loop) • trace h (t : Loop)) := by
    have hn : circleMap 0 1 t ≠ 0 := norm_pos_iff.mp (by rw [norm_circleMap_zero];norm_num)
    rw [deriv_circleMap,kernel,Lift,mode_eval,trace_eval,sub_zero]
    simp only [smul_eq_mul]
    field_simp
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul,Complex.real_smul]
  have hπ : ((2 * π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show 0 < 2*π by positivity).ne'
  rw [Complex.ofReal_div,Complex.ofReal_one]
  rw [←mul_assoc, mul_assoc Complex.I, mul_one_div, div_self hπ, mul_one]

theorem coefficient (h : OnRing G M r) (n : ℕ) :
    ‖fourierCoeff (trace h) n‖ ≤ M * (r⁻¹)^n := by
  have b := outer h n
  rw [at_unit h,norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ 2*π)] at b
  exact le_of_mul_le_mul_left b (by positivity : 0 < 2*π)

theorem even_coeff (h : OnRing G M r) (e : ∀ t : ℝ, G (circleMap 0 1 (-t)) = G (circleMap 0 1 t))
    (k : ℤ) : fourierCoeff (trace h) (-k) = fourierCoeff (trace h) k := by
  have f (t : ℝ) : fourier k (t : Loop) • trace h (t : Loop) =
      (fun x : ℝ => fourier (-k) (x : Loop) • trace h (x : Loop)) (-t) := by
    dsimp only
    rw [phase_eval,phase_eval,trace_eval,trace_eval,e,Complex.ofReal_neg,Int.cast_neg]
    ring_nf
  rw [fourierCoeff_eq_intervalIntegral _ _ (-π),fourierCoeff_eq_intervalIntegral _ k (-π),
    neg_neg,show -π+2*π=π by ring]
  congr 1
  rw [←show (∫ x : ℝ in -π.. -(-π), fourier (-k) (x : Loop) • trace h (x : Loop)) =
    ∫ x : ℝ in -π..π, fourier (-k) (x : Loop) • trace h (x : Loop) by rw [neg_neg]]
  rw [←intervalIntegral.integral_comp_neg]
  exact intervalIntegral.integral_congr (fun x _ => f x)

end Wits.Gaussian.V14.Interpolation.Fourier

end
end

-- V14NewGramModes a040fb931ceee149753327dea6a9becb9598c3e0f69ae3b9d54afffabfe6dbda
section
open Set Filter Topology MeasureTheory Real
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Fourier
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
set_option Elab.async false
attribute [local instance] circlePeriod
variable {r M : ℝ} {G : ℂ → ℂ}

def EvenOnUnit (G : ℂ → ℂ) :=
  ∀ t : ℝ, G (circleMap 0 1 (-t)) = G (circleMap 0 1 t)

theorem summable (h : OnRing G M r) (e : EvenOnUnit G) : Summable (fourierCoeff (trace h)) := by
  have hr := one_pos.trans h.radius
  have hs := (summable_geometric_of_lt_one (by positivity : 0 ≤ r⁻¹)
    (inv_lt_one_of_one_lt₀ h.radius)).mul_left M
  refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_,?_⟩
  · exact Summable.of_norm_bounded hs (coefficient h)
  apply Summable.of_norm_bounded hs
  intro n
  rw [even_coeff h e]
  exact coefficient h n

def cosineCoeff (b : ℤ → ℂ) (k : ℕ) : ℝ :=
  if k=0 then (b 0).re else 2 * (b k).re

theorem pair (b : ℤ → ℂ) (eb : ∀ k, b (-k) = b k) (t : ℝ) (k : ℕ) :
    cosineCoeff b k * mode k t =
    (b k * fourier k (t : Loop) + b (-(k:ℤ)) * fourier (-(k:ℤ)) (t : Loop)).re -
      (if k=0 then (b 0).re else 0) := by
  by_cases hk : k=0
  · subst k
    simp [cosineCoeff,mode,fourier_zero]
  rw [cosineCoeff,if_neg hk,if_neg hk,sub_zero,eb,fourier_neg,phase_eval,Int.cast_natCast]
  have eq : Complex.exp ((k:ℂ)*((t:ℂ)*Complex.I)) =
      Complex.exp (((k:ℝ)*t:ℝ) * Complex.I) := by push_cast;rw [mul_assoc]
  rw [eq,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
  simp [mode, -Complex.ofReal_cos, -Complex.ofReal_sin]
  ring

theorem expansion (h : OnRing G M r) (e : EvenOnUnit G) :
    Expansion M r (fun t => (G (circleMap 0 1 t)).re) := by
  let b := fourierCoeff (trace h)
  have hb (k : ℕ) : |(b k).re| ≤ M * (r⁻¹)^k :=
    (Complex.abs_re_le_norm _).trans (coefficient h k)
  refine ⟨cosineCoeff b,fun k => ?_,fun t _ => ?_⟩
  · by_cases hk : k=0
    · subst k
      have h₀ := hb 0
      simp only [pow_zero,mul_one,Nat.cast_zero] at h₀
      simp [cosineCoeff]
      linarith only [h₀,abs_nonneg (b 0).re]
    rw [cosineCoeff,if_neg hk,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb k) (by norm_num)
  have hf : HasSum (fun k : ℤ => b k * fourier k (t : Loop)) (G (circleMap 0 1 t)) := by
    rw [←trace_eval h]
    exact ContinuousMap.hasSum_apply (hasSum_fourier_series_of_summable (summable h e)) (t : Loop)
  have hs := (Complex.hasSum_re hf.nat_add_neg).sub (hasSum_ite_eq (0:ℕ) (b 0).re)
  simp only [fourier_zero,mul_one,Complex.add_re,add_sub_cancel_right] at hs
  exact hs.congr_fun (pair b (even_coeff h e) t)

end Wits.Gaussian.V14.Interpolation.Fourier

end
end

-- V14NewGramEllipse 016ea01e27b924dbe6e98b31c7afa59cc815256cfdc8caff688d84918306ea12
section
open Set Filter Topology MeasureTheory Real
noncomputable section
namespace Wits.Gaussian.V14.Interpolation
open Fourier
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000
set_option Elab.async false
variable {r M q : ℝ} {F : ℂ → ℂ}

def jouk (z : ℂ) := (z + z⁻¹)/2

theorem jouk_angle (t : ℝ) : jouk (circleMap 0 1 t) = (cos t : ℂ) := by
  rw [jouk,circleMap_zero,Complex.ofReal_one,one_mul,←Complex.exp_neg,
    show -((t:ℂ)*Complex.I) = -(t:ℂ)*Complex.I by ring,Complex.exp_mul_I,
    Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,Complex.ofReal_cos]
  ring

/-- Holomorphic on the ellipse, with the size estimate needed only
    on its boundary. The interval [-1,1] is included in the image. -/
structure Ellipse (M r : ℝ) (F : ℂ → ℂ) : Prop where
  radius : 1 < r
  regular : ∀ z : ℂ, ‖z‖ ∈ Icc 1 r → DifferentiableAt ℂ F (jouk z)
  bound : ∀ z : ℂ, ‖z‖ = r → ‖F (jouk z)‖ ≤ M

theorem Ellipse.toRing (a : Ellipse M r F) : OnRing (F ∘ jouk) M r := by
  refine ⟨a.radius,?_,a.bound⟩
  intro z hz
  have nh : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le one_pos hz.1)
  have hi := differentiableAt_fun_id (𝕜:=ℂ) (x:=z)
  exact (a.regular z hz).comp z ((hi.add (hi.inv nh)).div_const _)

theorem Ellipse.expands (a : Ellipse M r F) :
    Expansion M r (fun t => (F (cos t)).re) := by
  have e : EvenOnUnit (F ∘ jouk) := by
    intro t
    simp only [Function.comp_apply,jouk_angle,cos_neg]
  simpa only [Function.comp_apply,jouk_angle] using Fourier.expansion a.toRing e

theorem cell_ellipse (hq : |q| ≤ 1.15) (z : ℂ) (hz : ‖z‖ ∈ Icc 1 5.8) :
    ‖(q:ℂ) * jouk z‖ < 3.5 := by
  have hp : 0 < ‖z‖ := zero_lt_one.trans_le hz.1
  have h : ‖z‖+‖z‖⁻¹ ≤ 6 := by
    rw [←one_div,←le_sub_iff_add_le',div_le_iff₀ hp]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hz.1) (sub_nonneg.mpr hz.2),hz.1]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have hb : ‖jouk z‖ ≤ 3 := by
    rw [jouk,norm_div]
    have hs := norm_add_le z z⁻¹
    rw [norm_inv] at hs
    norm_num
    linarith only [hs,h]
  exact (mul_le_mul hq hb (norm_nonneg _) (by norm_num)).trans_lt (by norm_num)

theorem cell_expansion (hq : |q| ≤ 1.15)
    (hF : ∀ z : ℂ, ‖z‖ < 3.5 → DifferentiableAt ℂ F z ∧ ‖F z‖ ≤ M) :
    Expansion M 5.8 (fun t => (F ((q:ℂ) * cos t)).re) := by
  apply Ellipse.expands (F:=fun z => F ((q:ℂ)*z))
  refine ⟨by norm_num,?_,?_⟩
  · intro z hz
    exact (hF _ (cell_ellipse hq z hz)).1.comp _ ((differentiableAt_const (q:ℂ)).mul differentiableAt_fun_id)
  intro z hz
  exact (hF _ (cell_ellipse hq z ⟨by rw [hz];norm_num,hz.le⟩)).2

end Wits.Gaussian.V14.Interpolation

end
end
