/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.CP51CellA
public import WitsBenchmark.CP51CellB
public import WitsBenchmark.V14OuterArc_M

@[expose] public section

-- V14NewGramBernsteinTables e7c28e457a23a95c18778e542b29e1a53b37980e1c4963206dc379d15281984a
section
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Tables
set_option maxHeartbeats 10000000
set_option maxRecDepth 24000
set_option Elab.async false
open Outer

/-- Numerators of the absolute coefficient budgets before division by
    the fixed 8·10^20 denominator. The factor of 2 is per cell degree. -/
def column : List ℤ → ℕ
  | [] => 0
  | a::l => a.natAbs + column l

def budget : Outer.Polynomial → ℕ
  | [] => 0
  | a::l => column a + 2*budget l

def inspect (k : ℕ) (a : List ℤ) :=
  a.length == 21 && (a.drop (k+1)).all (fun v => v == 0) &&
    decide (column a < 50*Outer.scale)

def profile (k : ℕ) (l : Outer.Polynomial) :=
  l.length == 11 && l.all (inspect k) && decide (budget l < 50*Outer.scale)

def checked {n : ℕ} (k : ℕ) (c : Fin (n+1) → List ℤ) (p : Fin n → Outer.Polynomial) :=
  (List.finRange (n+1)).all (fun i => inspect k (c i)) &&
    (List.finRange n).all (fun i => profile k (p i))

theorem twelve : checked 20 Arc.cuts Arc.cells = true := by decide +kernel
theorem wide : checked 8 Wide13.cuts Wide13.cells = true := by decide +kernel
theorem local13 : checked 4 Local13.cuts Local13.cells = true := by decide +kernel

end Wits.Gaussian.V14.Interpolation.Bernstein.Tables

end
end

-- V14NewGramBernsteinDigit fa70d879543f7d5781be5a23a37a6160fb702530a1b22e1472fc4c0148d79126
section
open Finset
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Round
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000
set_option Elab.async false
variable {x X r y : ℝ} {n d : ℕ}

/-- Binary128 relative model plus exact rounding of nonnegative integers
    representable with a 113-bit significand. -/
def IntOp (x y : ℝ) := Fl x y ∧ ∀ u : ℕ, x=u → u ≤ 2^113 → y=x

/-- Decimal parser update 10*v + character - '0'. -/
def Digit (x : ℝ) (d : ℕ) (y : ℝ) :=
  ∃ a b : ℝ, IntOp (10*x) a ∧ IntOp (a+((d:ℝ)+48)) b ∧ IntOp (b-48) y

theorem Digit.exact (h : Digit (n:ℝ) d y) (hd : d ≤ 9) (hn : n ≤ 10^32) :
    y = ((10*n+d:ℕ):ℝ) := by
  obtain ⟨a,b,ha,hb,hy⟩ := h
  have h₁ := ha.2 (10*n) (by push_cast;rfl) (by norm_num at hn ⊢;omega)
  have h₂ := hb.2 (10*n+d+48) (by rw [h₁];push_cast;ring) (by norm_num at hn ⊢;omega)
  have h₃ : b-48 = ((10*n+d:ℕ):ℝ) := by rw [h₂,h₁];push_cast;ring
  exact (hy.2 _ h₃ (by norm_num at hn ⊢;omega)).trans h₃

theorem Digit.step (h : Digit X d y) (hd : d ≤ 9) (hx : 1e32 ≤ x)
    (hr : 0 ≤ r) (hu : r ≤ 2e-32) (he : |X-x| ≤ r*x) :
    |y-(10*x+d)| ≤ (r+3.5e-34)*(10*x+d) := by
  obtain ⟨a,b,ha,hb,hy⟩ := h
  have hp : 0 ≤ x := by linarith only [hx]
  have h₁ : |X| ≤ 1.001*x := (transport he (abs_of_nonneg hp).le).trans
    (by linarith only [hp,mul_le_mul_of_nonneg_right hu hp])
  have h₂ : |10*X| ≤ 10.01*x :=
    (mul_bound (show |(10:ℝ)| ≤ 10 by norm_num) h₁).trans_eq (by ring)
  have h₃ := ha.1.err h₂
  have h₄ : |(d:ℝ)+48| ≤ 57 := by
    rw [abs_of_nonneg (by positivity)]
    have hh : (d:ℝ) ≤ 9 := by exact_mod_cast hd
    linarith only [hh]
  have h₅ : |a+((d:ℝ)+48)| ≤ 10.02*x :=
    (binary_sum (transport h₃ h₂) h₄).trans (by linarith only [hx])
  have h₆ := hb.1.err h₅
  have h₇ : |b-48| ≤ 10.03*x :=
    (abs_sub _ _).trans ((add_le_add (transport h₆ h₅)
      (show |(48:ℝ)| ≤ 48 by norm_num)).trans (by linarith only [hx]))
  have h₈ := hy.1.err h₇
  have h₉ := bound_times (show |(10:ℝ)| ≤ 10 by norm_num) he
  rw [show y-(10*x+d) = (y-(b-48))+(b-(a+((d:ℝ)+48)))+(a-10*X)+(10*X-10*x) by ring]
  exact (binary_sum (binary_sum (binary_sum h₈ h₆) h₃) h₉).trans
    (by linarith only [hx,Nat.cast_nonneg (α:=ℝ) d,
      mul_nonneg hr (Nat.cast_nonneg (α:=ℝ) d)])

end Wits.Gaussian.V14.Interpolation.Bernstein.Round

end
end

-- V14NewGramBernsteinExponential 09e7651d0cbbe204fde696e408536fe63f4bd7f734ef8dd6b94a326c70110f2d
section
open Finset Real
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Round
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000
set_option Elab.async false
variable {x s : ℝ} {n : ℕ}

/-- First n terms of exp, beginning at order zero. -/
def Esum (n : ℕ) (x : ℝ) := ∑ i ∈ range n, term i x

theorem exp_diff (n : ℕ) (x : ℝ) : HasDerivAt (Esum (n+1)) (Esum n x) x := by
  have h : Esum (n+1) = fun t => (∑ i ∈ range n, term (i+1) t)+1 := by
    funext t
    rw [Esum,sum_range_succ']
    simp [term]
  rw [h]
  exact (HasDerivAt.fun_sum (u:=range n)
    (A:=fun i t => term (i+1) t)
    (fun i _ => diff_term i x)).add_const _

theorem exp_small (hx : x ≤ 0.066) : exp x ≤ 1.08 := by
  have h : 0.934 ≤ (exp x)⁻¹ := by
    rw [← exp_neg]
    linarith only [hx,add_one_le_exp (-x)]
  have hp := mul_le_mul_of_nonneg_right h (exp_pos x).le
  rw [inv_mul_cancel₀ (exp_pos x).ne'] at hp
  linarith only [hp]

theorem scaled_majorant {g d : ℝ → ℝ}
    (h₀ : g 0 = 0) (hd : ∀ x, HasDerivAt g (d x) x)
    (hb : ∀ t, 0 ≤ t → t ≤ x → d t ≤ 1.1*term n t)
    (hx : 0 ≤ x) : g x ≤ 1.1*term (n+1) x := by
  rcases hx.eq_or_lt with rfl|u
  · simp [h₀,term]
  have h (t : ℝ) := ((diff_term n t).const_mul 1.1).sub (hd t)
  obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope _ _ u
    (fun t _ => (h t).continuousAt.continuousWithinAt) (fun t _ => h t)
  have b := sub_nonneg.mpr (hb y hy.1.le hy.2.le)
  change 1.1*term n y - d y = _ at he
  rw [he,sub_zero] at b
  have q := (le_div_iff₀ u).mp b
  rw [zero_mul] at q
  have h₁ : term (n+1) 0 = 0 := by simp [term]
  change 0 ≤ 1.1*term (n+1) x - g x - (1.1*term (n+1) 0 - g 0) at q
  linarith only [q,h₀,h₁]

theorem scaled_abs {g d : ℝ → ℝ} (h₀ : g 0 = 0) (hd : ∀ x, HasDerivAt g (d x) x)
    (hb : ∀ t, 0 ≤ t → t ≤ x → |d t| ≤ 1.1*term n t)
    (hx : 0 ≤ x) : |g x| ≤ 1.1*term (n+1) x := by
  refine abs_le.mpr ⟨?_,scaled_majorant h₀ hd (fun t ht hu => (abs_le.mp (hb t ht hu)).2) hx⟩
  have h := scaled_majorant (g:=fun t => -g t) (d:=fun t => -d t) (n:=n)
    (by simp [h₀]) (fun t => (hd t).neg)
    (fun t ht hu => neg_le.mp ((abs_le.mp (hb t ht hu)).1)) hx
  exact neg_le.mp h

theorem exp_signed (hs : |s| ≤ 1) (n : ℕ) (hx : 0 ≤ x) (hu : x ≤ 0.066) :
    |exp (s*x)-Esum n (s*x)| ≤ 1.1*term n x := by
  induction n generalizing x with
  | zero =>
    have h : s*x ≤ 0.066 := (mul_le_of_le_one_left hx (le_trans
      (le_abs_self _) hs)).trans hu
    simp only [Esum,range_zero,sum_empty,sub_zero,abs_of_pos (exp_pos _)]
    exact (exp_small h).trans (by norm_num [term])
  | succ n ih =>
    refine scaled_abs (g:=fun t => exp (s*t)-Esum (n+1) (s*t))
      (d:=fun t => (exp (s*t)-Esum n (s*t))*s) ?_ ?_ ?_ hx
    · try dsimp only
      rw [mul_zero,exp_zero,Esum,sum_range_succ']
      simp [term]
    · intro t
      have h : HasDerivAt (fun u => s*u) s t := by simpa using (hasDerivAt_id' t).const_mul s
      exact ((hasDerivAt_exp (s*t)).sub (exp_diff n (s*t))).comp t h
    intro t ht ht'
    exact (mul_bound (ih ht (ht'.trans hu)) hs).trans_eq (mul_one _)

theorem exp_remainder (n : ℕ) (hx : |x| ≤ 0.066) :
    |exp x-Esum n x| ≤ 1.1*term n |x| := by
  rcases le_total 0 x with h|h
  · have hh := exp_signed (s:=1) (by norm_num) n (abs_nonneg x) hx
    simpa only [abs_of_nonneg h,one_mul] using hh
  have hh := exp_signed (s:=-1) (by norm_num) n (abs_nonneg x) hx
  simpa only [abs_of_nonpos h,neg_one_mul,neg_neg] using hh

theorem exp25 (hx : |x| ≤ 0.066) :
    |exp x-Esum 26 x| ≤ 1.1*0.066^26/(Nat.factorial 26) ∧
    (1.1*0.066^26/((Nat.factorial 26):ℝ) < 1e-55) := by
  constructor
  · apply (exp_remainder 26 hx).trans
    rw [term,← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx 26)
        (by norm_num)) (by positivity)
  norm_num [Nat.factorial]

theorem exp_absolute (hx : |x| ≤ 0.066) : ∑ i ∈ range 26, |term i x| < 1.1 := by
  have h : ∑ i ∈ range 26, |term i x| = Esum 26 |x| := by
    unfold Esum
    refine sum_congr rfl fun i _ => ?_
    rw [term,abs_div,abs_pow,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) i.factorial),term]
  rw [h]
  have h' := exp25 (x:=|x|) (by rwa [abs_abs])
  linarith only [exp_small hx,(abs_le.mp h'.1).1,h'.2]

end Wits.Gaussian.V14.Interpolation.Bernstein.Round

end
end

-- V14NewGramBernsteinExpHorner 2ef7755e2b64e2cf2950d88e83567e5203f0072750f11e016153730eeb22c4ed
section
open Finset Real
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Round
set_option maxHeartbeats 1400000
set_option maxRecDepth 9000
set_option Elab.async false
variable {x y z t : ℝ} {k : ℕ} {s : ℕ → ℝ}

def ExpStep (t : ℝ) (k : ℕ) (x y : ℝ) :=
  ∃ a b c : ℝ, Fl t a ∧ Fl (x*a) b ∧ Fl (b/((k:ℝ)+1)) c ∧ Fl (1+c) y

def ExpHorner (t y : ℝ) :=
  ∃ s : ℕ → ℝ, s 25 = 1 ∧ s 0 = y ∧ ∀ k < 25, ExpStep t k (s (k+1)) (s k)

theorem ExpStep.error (h : ExpStep t k x y) (ht : |t| ≤ 0.066)
    (hx : |x| ≤ 2) : |y-(1+x*t/((k:ℝ)+1))| ≤ 5e-34 ∧ |y| ≤ 2 := by
  obtain ⟨a,b,c,h₁,h₂,h₃,h₄⟩ := h
  have hk : 1 ≤ (k:ℝ)+1 := by linarith only [Nat.cast_nonneg (α:=ℝ) k]
  have hk' : 0 < (k:ℝ)+1 := by linarith only [hk]
  have e₁ := h₁.err ht
  have u := mul_bound hx (transport e₁ ht)
  have e₂ := h₂.err u
  have e₃ : |b/((k:ℝ)+1)-x*t/((k:ℝ)+1)| ≤ 1e-34 :=
    quot_bound (chain e₂ (bound_times hx e₁)) hk' (by linarith only [hk])
  have b₂ : |b/((k:ℝ)+1)| ≤ 0.14 :=
    div_bound (transport e₂ u) hk' (by linarith only [hk])
  have e₄ := h₃.err b₂
  have b₃ := binary_sum (show |(1:ℝ)| ≤ 1 by norm_num) (transport e₄ b₂)
  have e₅ := h₄.err b₃
  constructor
  · have e₆ := chain e₄ e₃
    have hh : |(1+c) - (1+x*t/((k:ℝ)+1))| ≤ 1e-34*0.14+1e-40+1e-34 := by
      rw [add_sub_add_left_eq_sub]
      exact e₆
    exact (chain e₅ hh).trans (by norm_num)
  exact (transport e₅ b₃).trans (by norm_num)

def expAt (s : ℕ → ℝ) (t : ℝ) (k : ℕ) := Esum k t + term k t*s k

theorem exp_advance (s : ℕ → ℝ) (t : ℝ) (k : ℕ) :
    expAt s t k - expAt s t (k+1) =
      term k t*(s k-(1+s (k+1)*t/((k:ℝ)+1))) := by
  rw [expAt,expAt,term_step,Esum,Esum,sum_range_succ]
  ring

theorem ExpHorner.error (h : ExpHorner t y) (ht : |t| ≤ 0.066) :
    |y-Esum 26 t| < 1e-31 := by
  obtain ⟨s,h₀,rfl,hs⟩ := h
  have h₁ (k : ℕ) (hk : k ≤ 25) : |s k| ≤ 2 := by
    induction hk using Nat.decreasingInduction with
    | self => rw [h₀,abs_one];norm_num
    | of_succ i hi ih => exact ((hs i hi).error ht ih).2
  have h₂ (k : ℕ) (hk : k ≤ 25) :
      |s 0-expAt s t k| ≤ (∑ j ∈ range k, |term j t|)*5e-34 := by
    induction k with
    | zero => simp [expAt,Esum,term]
    | succ k ih =>
      have h₃ := ((hs k hk).error ht (h₁ _ hk)).1
      have h₄ : |expAt s t k - expAt s t (k+1)| ≤ |term k t| *5e-34 := by
        rw [exp_advance,abs_mul]
        exact mul_le_mul_of_nonneg_left h₃ (abs_nonneg _)
      rw [sum_range_succ,add_mul]
      exact chain (ih (by omega)) h₄
  have hr := h₂ 25 le_rfl
  have h₃ : expAt s t 25 = Esum 26 t := by
    rw [expAt,h₀,mul_one,Esum,Esum,sum_range_succ (n:=25)]
  rw [h₃] at hr
  have ha := exp_absolute ht
  rw [sum_range_succ (n:=25)] at ha
  exact hr.trans_lt (by linarith only [ha,abs_nonneg (term 25 t)])

end Wits.Gaussian.V14.Interpolation.Bernstein.Round

end
end

-- V14NewGramBernsteinPosterior 43bceb24d7e742acca7e3c01996bbbc8f2cd1c0e60801b5a5bbff7628277dd1a
section
open Finset
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Arithmetic
set_option maxHeartbeats 1300000
set_option maxRecDepth 9000
set_option Elab.async false
open Round

def loss (t : ℝ) := t / (1-t)

theorem loss_nonneg {t : ℝ} (ht : 0 ≤ t) (hu : t < 1) : 0 ≤ loss t :=
  div_nonneg ht (by linarith)

theorem loss_mono {s t : ℝ} (hs : s ≤ t) (hu : t < 1) : loss s ≤ loss t := by
  unfold loss
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith only [hs]

/-- A finite product of relative factors, using the sum of their individual
    allowances.  Repetition of a rounded quantity is counted with multiplicity. -/
theorem factor_product {ι : Type} (s : Finset ι) (u f : ι → ℝ)
    (he : ∀ i ∈ s, |f i - 1| ≤ u i)
    (ht : ∑ i ∈ s, u i < 1) : |(∏ i ∈ s, f i)-1| ≤ loss (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [loss]
  | @insert i s hi ih =>
    rw [sum_insert hi] at ht
    rw [sum_insert hi,prod_insert hi]
    have hi' := he i (mem_insert_self i _)
    have hs (j) (hj : j ∈ s) := he j (mem_insert_of_mem hj)
    have hu : 0 ≤ u i := (abs_nonneg _).trans hi'
    have hv : 0 ≤ ∑ j ∈ s, u j := sum_nonneg fun j hj => (abs_nonneg _).trans (hs j hj)
    have hv' : ∑ j ∈ s, u j < 1 := by linarith
    have hk := ih hs hv'
    have hi'' : |f i| ≤ u i+1 := transport hi' (by norm_num)
    rw [show f i * (∏ j ∈ s, f j)-1 =
        f i * ((∏ j ∈ s, f j)-1) + (f i-1) by ring]
    refine (abs_add_le _ _).trans ((add_le_add (mul_bound hi'' hk) hi').trans ?_)
    let x := ∑ j ∈ s, u j
    change (u i+1)*loss x + u i ≤ loss (u i+x)
    have h : (u i+1)*loss x + u i = (u i+x)/(1-x) := by
      unfold loss
      field_simp [show 1-x ≠ 0 from ne_of_gt (sub_pos.mpr hv')]
      ring
    rw [h]
    exact div_le_div_of_nonneg_left (add_nonneg hu hv)
      (sub_pos.mpr ht) (by linarith only [hu])

variable {d n dh nh eps dz g y : ℝ}
def beforeDiv (g dz : ℝ) := (46.02*g+dz)/(1-g)
def post (g eps dz : ℝ) := beforeDiv g dz + 24*eps

theorem div_error (hd : 0 < d) (hg : g < 1)
    (hn : |n| ≤ 23.01*d) (hdh : |dh-d| ≤ g*d)
    (hnh : |nh-n| ≤ (23.01*g+dz)*d) :
    0 < dh ∧ |nh/dh-n/d| ≤ beforeDiv g dz := by
  have hp : 0 < (1-g)*d := mul_pos (by linarith) hd
  have hh : (1-g)*d ≤ dh := by linarith only [(abs_le.mp hdh).1]
  have hd' : 0 < dh := hp.trans_le hh
  have hsize : |n/d| ≤ 23.01 := by
    rw [abs_div,abs_of_pos hd]
    exact (div_le_iff₀ hd).mpr hn
  refine ⟨hd',?_⟩
  rw [show nh/dh-n/d = ((nh-n)-(dh-d)*(n/d))/dh by field_simp;ring,
    abs_div, abs_of_pos hd']
  have hnum := (abs_sub _ _).trans (add_le_add hnh (mul_bound hdh hsize))
  apply (div_le_div_of_nonneg_left (abs_nonneg _) hp hh).trans
  rw [beforeDiv,div_le_div_iff₀ hp (sub_pos.mpr hg)]
  linarith only [mul_le_mul_of_nonneg_right hnum (sub_nonneg.mpr hg.le)]

def Tiny := (1/10 : ℝ)^4000

theorem tiny_le : Tiny ≤ 1e-200 := by
  refine (pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤1/10) (by norm_num)
    (by decide : 200 ≤ 4000)).trans ?_
  norm_num

/-- Division and the final signed rounding.  Both supported precisions are
    allowed.  No relative lower bound on the signed numerator is used. -/
theorem posterior (hd : 0 < d) (hg : g < 1)
    (hn : |n| ≤ 23.01*d) (hdh : |dh-d| ≤ g*d)
    (hnh : |nh-n| ≤ (23.01*g+dz)*d)
    (hu : 1e-34 ≤ eps) (hp : beforeDiv g dz ≤ 0.01)
    (hy : |y-nh/dh| ≤ eps*|nh/dh|+Tiny) :
    0 < dh ∧ |y-n/d| ≤ post g eps dz := by
  obtain ⟨h₁,h₂⟩ := div_error hd hg hn hdh hnh
  have hsize : |n/d| ≤ 23.01 := by
    rw [abs_div,abs_of_pos hd]
    exact (div_le_iff₀ hd).mpr hn
  have hs : |nh/dh| ≤ 23.02 := (transport (h₂.trans hp) hsize).trans (by norm_num)
  refine ⟨h₁,(Round.chain hy h₂).trans ?_⟩
  unfold post
  linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ eps by linarith),hu,tiny_le]

end Wits.Gaussian.V14.Interpolation.Bernstein.Arithmetic

end
end

-- V14NewGramBernsteinExpSquare bcfdd944c351f967d27ccc89a3f8a9d6539aae095b5654e21cc10cc5b04710db
section
open Finset Real
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Round
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
set_option Elab.async false
variable {x y z e : ℝ} {k : ℕ}

theorem exp_lower_270 (hx : -270 ≤ x) : 1e-163 ≤ exp x := by
  have h₁ : exp 1 ≤ 4 := by
    rw [show (1:ℝ) = (16:ℕ)*(1/16:ℝ) by norm_num,exp_nat_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le (exp_small (by norm_num)) 16).trans (by norm_num)
  have h₂ : exp 270 ≤ 1e163 := by
    rw [show (270:ℝ) = (270:ℕ)*(1:ℝ) by norm_num,exp_nat_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le h₁ 270).trans (by norm_num; grind)
  apply le_trans _ (exp_le_exp.mpr hx)
  rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)]
  linarith only [h₂]

theorem exp_square (he : 1.2e-31 ≤ e) (hu : e ≤ 1e-27)
    (hx : 0 < x) (hl : 1e-163 ≤ x^2)
    (hy : |y-x| ≤ e*x) (hz : Fl (y*y) z) :
    |z-x^2| ≤ (e*2.01)*x^2 := by
  have hs : |y| ≤ 1.001*x :=
    (transport hy (abs_of_pos hx).le).trans
      (by linarith only [hx,mul_le_mul_of_nonneg_right hu hx.le])
  have h₁ := binary_sum hs (abs_of_pos hx).le
  have h₂ := mul_bound hy h₁
  rw [show (y-x)*(y+x) = y*y-x^2 by ring] at h₂
  have h₃ := hz.trans (add_le_add
    (mul_le_mul_of_nonneg_left (mul_bound hs hs) (by norm_num)) Arithmetic.tiny_le)
  exact (chain h₃ h₂).trans (by
    linarith only [hl,mul_le_mul_of_nonneg_right he (sq_nonneg x)])

def expScale (x : ℝ) (k : ℕ) := x/4096 * 2^k
def expLoss (k : ℕ) := (1.2e-31:ℝ)*2.01^k

theorem scale_lower (hx : |x| ≤ 270) (hk : k ≤ 12) : -270 ≤ expScale x k := by
  have h₁ : (2:ℝ)^k ≤ 4096 := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk).trans
    (by norm_num)
  have h₂ := mul_le_mul_of_nonneg_right (abs_le.mp hx).1
    (show (0:ℝ) ≤ 2^k by positivity)
  unfold expScale
  linarith only [h₁,h₂]

theorem loss_bounds (hk : k ≤ 12) : 1.2e-31 ≤ expLoss k ∧ expLoss k < 1e-27 := by
  unfold expLoss
  constructor
  · exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2.01) hk)
    (by norm_num : (0:ℝ) ≤ 1.2e-31)).trans_lt (by norm_num)

/-- The 25-stage evaluation followed by twelve binary128 squarings. -/
def EqTrace (x y : ℝ) :=
  ∃ s : ℕ → ℝ, ExpHorner (x/4096) (s 0) ∧
    (∀ i < 12, Fl (s i*s i) (s (i+1))) ∧ s 12 = y

theorem exp_accuracy (hx : |x| ≤ 270) (h : EqTrace x y) :
    |y-exp x| < 1e-27 * exp x := by
  obtain ⟨s,h₀,hs,rfl⟩ := h
  have h₁ : |x/4096| ≤ 0.066 := div_bound hx (by norm_num) (by norm_num)
  have h₂ (k) (hk : k ≤ 12) :
      |s k-exp (expScale x k)| ≤ expLoss k * exp (expScale x k) := by
    induction k with
    | zero =>
      have hh := h₀.error h₁
      obtain ⟨hd,hu⟩ := exp25 h₁
      rw [abs_sub_comm] at hd
      simp only [expScale,expLoss,pow_zero,mul_one]
      exact (chain hh.le hd).trans (by
        linarith only [hu,(abs_le.mp h₁).1,add_one_le_exp (x/4096)])
    | succ k ih =>
      have h₃ : exp (expScale x (k+1)) = exp (expScale x k)^2 := by
        rw [show expScale x (k+1) = expScale x k + expScale x k by
          unfold expScale;rw [pow_succ];ring,exp_add,sq]
      have hl := exp_lower_270 (scale_lower hx hk)
      rw [h₃] at hl ⊢
      have he := loss_bounds (k:=k) (by omega)
      rw [show expLoss (k+1) = expLoss k*2.01 by unfold expLoss;rw [pow_succ];ring]
      exact exp_square he.1 he.2.le (exp_pos _) hl (ih (by omega)) (hs k hk)
  have h₃ := h₂ 12 le_rfl
  rw [show expScale x 12 = x by unfold expScale;ring] at h₃
  exact h₃.trans_lt (mul_lt_mul_of_pos_right (loss_bounds le_rfl).2 (exp_pos _))

end Wits.Gaussian.V14.Interpolation.Bernstein.Round

end
end

-- V14NewGramBernsteinMesh 6bb7c3cb72fb6056a8bf4f1ef340150595da47b6e7997a0ff1ab5065523dfbef
section
open Finset
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Arithmetic
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000
set_option Elab.async false
open Round
variable {ι : Type} {s : Finset ι} {f w z zh : ι → ℝ} {t A x d n eps dz y : ℝ}

/-- Relative factors acting on one summand along its path of operations.
    Each |fᵢ-1| is counted separately, including reused rounded operations. -/
def Factors (t x : ℝ) := ∃ (k : ℕ) (f : ℕ → ℝ),
  (∑ j ∈ range k, |f j - 1|) ≤ t ∧ x = ∏ j ∈ range k, f j

theorem Factors.error (h : Factors t x) (hu : t < 1) : |x-1| ≤ loss t := by
  obtain ⟨k,f,hs,rfl⟩ := h
  exact (factor_product _ (fun j => |f j-1|) f (fun _ _ => le_rfl)
    (hs.trans_lt hu)).trans (loss_mono hs hu)

theorem Factors.one (ht : 0 ≤ t) : Factors t 1 :=
  ⟨0,fun _ => 1,by simpa using ht,by simp⟩

theorem Factors.mul {h u : ℝ} (hf : Factors t x) (hh : |h-1| ≤ u) :
    Factors (t+u) (x*h) := by
  obtain ⟨k,f,hs,rfl⟩ := hf
  refine ⟨k+1,fun j => if j < k then f j else h,?_,?_⟩
  · simp only [sum_range_succ,if_neg (lt_irrefl k)]
    refine add_le_add (le_trans (b:=∑ j ∈ range k, |f j-1|) ?_ hs) hh
    exact le_of_eq (sum_congr rfl fun j hj => by rw [if_pos (mem_range.mp hj)])
  rw [prod_range_succ,if_neg (lt_irrefl k)]
  congr 1
  exact prod_congr rfl fun j hj => by rw [if_pos (mem_range.mp hj)]

def SumPaths (s : Finset ι) (f : ι → ℝ) (t x : ℝ) :=
  ∃ a : ι → ℝ, (∀ i ∈ s, Factors t (a i)) ∧ x = ∑ i ∈ s, f i * a i

theorem SumPaths.error (h : SumPaths s f t x) (hu : t < 1) :
    |x-∑ i ∈ s, f i| ≤ loss t * ∑ i ∈ s, |f i| := by
  obtain ⟨a,ha,rfl⟩ := h
  rw [← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i hi
  rw [show f i*a i - f i = (a i-1)*f i by ring,abs_mul]
  exact mul_le_mul_of_nonneg_right ((ha i hi).error hu) (abs_nonneg _)

theorem weighted_size (hw : ∀ i ∈ s, 0 ≤ w i) (hz : ∀ i ∈ s, |z i| ≤ A) :
    ∑ i ∈ s, |w i*z i| ≤ A * ∑ i ∈ s, w i := by
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [abs_mul,abs_of_nonneg (hw i hi),mul_comm]
  exact mul_le_mul_of_nonneg_right (hz i hi) (hw i hi)

theorem weighted_diff (hw : ∀ i ∈ s, 0 ≤ w i) (hz : ∀ i ∈ s, |zh i-z i| ≤ A) :
    |(∑ i ∈ s, w i*zh i) - ∑ i ∈ s, w i*z i| ≤ A * ∑ i ∈ s, w i := by
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub]
  exact (abs_sum_le_sum_abs _ _).trans (weighted_size hw hz)

/-- Per-observation posterior error computed from the paths of operations in
    the separate density and numerator sums. Negative noise is allowed. -/
theorem mesh_posterior (ht : 0 ≤ t) (hu : t < 1) (hg : loss t < 1)
    (he : 1e-34 ≤ eps) (hp : beforeDiv (loss t) dz ≤ 0.01)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hd : 0 < ∑ i ∈ s, w i)
    (hz : ∀ i ∈ s, |z i| ≤ 23.01) (hz' : ∀ i ∈ s, |zh i| ≤ 23.01)
    (hzs : ∀ i ∈ s, |zh i-z i| ≤ dz)
    (h₁ : SumPaths s w t d) (h₂ : SumPaths s (fun i => w i*zh i) t n)
    (hy : |y-n/d| ≤ eps*|n/d|+Tiny) :
    0 < d ∧ |y-(∑ i ∈ s, w i*z i)/(∑ i ∈ s, w i)| ≤ post (loss t) eps dz := by
  refine posterior hd hg ((abs_sum_le_sum_abs _ _).trans (weighted_size hw hz))
    ?_ ?_ he hp hy
  · exact (h₁.error hu).trans_eq (congrArg (loss t * ·)
      (sum_congr rfl fun i hi => abs_of_nonneg (hw i hi)))
  have h := (h₂.error hu).trans (mul_le_mul_of_nonneg_left
    (weighted_size hw hz') (loss_nonneg ht hu))
  exact (Round.chain h (weighted_diff hw hzs)).trans_eq (by ring)

end Wits.Gaussian.V14.Interpolation.Bernstein.Arithmetic

end
end

-- V14NewGramBernsteinRelative 72847a3d9e29760c3b762a24de2bd9c54b4dc3b8b4da53f9ae1de031f7b3f7f8
section
open Finset Real
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Arithmetic
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option Elab.async false
open Round
variable {x y z X Y t u r : ℝ}

theorem Factors.concat (hx : Factors t x) (hy : Factors u y) : Factors (t+u) (x*y) := by
  obtain ⟨k,f,hf,rfl⟩ := hx
  obtain ⟨l,g,hg,rfl⟩ := hy
  let a := fun i => if i<k then f i else g (i-k)
  have h₁ (i) (hi : i ∈ range k) : a i = f i := if_pos (mem_range.mp hi)
  have h₂ (i) : a (k+i) = g i := by simp [a,not_lt.mpr (Nat.le_add_right k i)]
  refine ⟨k+l,a,?_,?_⟩
  · rw [sum_range_add]
    simp_rw [h₂]
    exact add_le_add (le_trans (le_of_eq (sum_congr rfl (fun i hi => by rw [h₁ i hi]))) hf) hg
  rw [prod_range_add]
  simp_rw [h₂]
  rw [prod_congr rfl h₁]

theorem Factors.weaken (h : Factors t x) (ht : t ≤ u) : Factors u x := by
  obtain ⟨k,f,hf,rfl⟩ := h
  exact ⟨k,f,hf.trans ht,rfl⟩

/-- Relative arithmetic factors are attached to the ideal real input. -/
def Relative (t x y : ℝ) := ∃ a, Factors t a ∧ y=x*a

theorem Relative.base (x : ℝ) : Relative 0 x x := ⟨1,Factors.one le_rfl,(mul_one _).symm⟩

theorem Relative.single (h : |r-1| ≤ t) (x : ℝ) : Relative t x (x*r) := by
  have hh := (Factors.one (le_refl (0:ℝ))).mul h
  rw [one_mul,zero_add] at hh
  exact ⟨r,hh,rfl⟩

theorem Relative.of_pct (hx : x ≠ 0) (h : |y-x| ≤ t*|x|) : Relative t x y := by
  have hr : |y/x-1| ≤ t := by
    rw [show y/x-1 = (y-x)/x by field_simp,abs_div]
    exact (div_le_iff₀ (abs_pos.mpr hx)).mpr h
  simpa only [mul_div_cancel₀ _ hx] using Relative.single hr x

theorem Relative.weaken (h : Relative t x y) (ht : t ≤ u) : Relative u x y := by
  obtain ⟨a,ha,rfl⟩ := h
  exact ⟨a,ha.weaken ht,rfl⟩

theorem Relative.compose (h : Relative t x y) (k : Relative u y z) :
    Relative (t+u) x z := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := k
  exact ⟨a*b,ha.concat hb,mul_assoc _ _ _⟩

theorem Relative.mul (h : Relative t x y) (k : Relative u X Y) :
    Relative (t+u) (x*X) (y*Y) := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := k
  exact ⟨a*b,ha.concat hb,by ring⟩

theorem Relative.pow (h : Relative t x y) (n : ℕ) : Relative (n*t) (x^n) (y^n) := by
  induction n with
  | zero => simpa using Relative.base 1
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,pow_succ,pow_succ]
    exact ih.mul h

theorem Relative.accuracy (h : Relative t x y) (ht : t < 1) :
    |y-x| ≤ loss t * |x| := by
  obtain ⟨a,ha,rfl⟩ := h
  rw [show x*a-x=(a-1)*x by ring]
  exact mul_bound (ha.error ht) le_rfl

theorem Relative.eqTrace (h : EqTrace x y) (hx : |x| ≤ 270) :
    Relative 1e-27 (exp x) y := by
  apply Relative.of_pct (exp_pos x).ne'
  rw [abs_of_pos (exp_pos _)]
  exact (exp_accuracy hx h).le

theorem Relative.exp_shift (h : |y-x| ≤ t) (ht : t ≤ 0.001) :
    Relative (1.01*t) (exp x) (exp y) := by
  have hh : |exp (y-x)-1| ≤ 1.01*t := by
    have ht' := (abs_nonneg _).trans h
    have h₁ := add_one_le_exp (y-x)
    have h₂ := mul_le_mul_of_nonneg_right (add_one_le_exp (-(y-x))) (exp_pos (y-x)).le
    rw [exp_neg,inv_mul_cancel₀ (exp_pos _).ne'] at h₂
    have h₃ := mul_le_mul_of_nonneg_right (abs_le.mp h).2 (exp_pos (y-x)).le
    have h₄ : exp (y-x) ≤ 1.01 := by
      linarith only [h₂,h₃,mul_le_mul_of_nonneg_right ht (exp_pos (y-x)).le]
    exact abs_le.mpr ⟨by linarith only [h₁,(abs_le.mp h).1,ht'],
      by linarith only [h₂,h₃,mul_le_mul_of_nonneg_left h₄ ht',ht']⟩
  have h₅ := Relative.single hh (exp x)
  rwa [← exp_add,add_sub_cancel] at h₅

end Wits.Gaussian.V14.Interpolation.Bernstein.Arithmetic

end
end

-- V14NewGramBernsteinDecimal e51db6b251b8cec7d0daa173bdb158761a323e715d502cb89e22f7925e859471
section
open Finset
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Round
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000
set_option Elab.async false
open Arithmetic

inductive Parse : ℕ → ℕ → ℝ → Prop where
  | start : Parse 0 0 0
  | append {k n d : ℕ} {x y : ℝ} :
      Parse k n x → d ≤ 9 → Digit x d y → Parse (k+1) (10*n+d) y

variable {k n d : ℕ} {x y v w : ℝ}

theorem Parse.size (h : Parse k n x) : n < 10^k := by
  induction h with
  | start => norm_num
  | append h hd hy ih => rw [pow_succ];omega

theorem Parse.small (h : Parse k n x) (hn : n ≤ 10^33) : x = n := by
  induction h with
  | start => norm_num
  | @append k n d x y h hd hy ih =>
    have h₀ : n ≤ 10^32 := by norm_num at hn ⊢;omega
    rw [ih (by omega)] at hy
    exact hy.exact hd h₀

theorem Parse.exact33 (h : Parse k n x) (hk : k ≤ 33) : x = n :=
  h.small (h.size.le.trans (pow_le_pow_right₀ (by decide) hk))

def parseLoss (k : ℕ) := ((k-33:ℕ):ℝ)*3.5e-34

theorem parse_limit (hk : k ≤ 82) : parseLoss k ≤ 1.72e-32 := by
  have h : ((k-33:ℕ):ℝ) ≤ 49 := by exact_mod_cast (show k-33 ≤ 49 by omega)
  unfold parseLoss
  linarith only [h]

theorem Parse.bound (h : Parse k n x) (hk : k ≤ 82) : |x-n| ≤ parseLoss k*n := by
  induction h with
  | start => simp
  | @append k n d x y h hd hy ih =>
    by_cases h₀ : n ≤ 10^32
    · rw [h.small (by omega)] at hy
      rw [hy.exact hd h₀,sub_self,abs_zero]
      unfold parseLoss
      positivity
    have hs : 33 ≤ k := by
      by_contra! hg
      exact h₀ (h.size.le.trans (pow_le_pow_right₀ (by decide) (by omega)))
    have hn : 1e32 ≤ (n:ℝ) := by
      norm_num
      exact_mod_cast (lt_of_not_ge h₀).le
    have he := hy.step hd hn (show 0 ≤ parseLoss k by unfold parseLoss;positivity)
      ((parse_limit (by omega : k ≤ 82)).trans (by norm_num)) (ih (by omega))
    have h₁ : parseLoss (k+1) = parseLoss k + 3.5e-34 := by
      unfold parseLoss
      rw [show k+1-33=k-33+1 by omega,Nat.cast_succ]
      ring
    rw [h₁]
    push_cast
    exact he

theorem Parse.accuracy (h : Parse k n x) (hk : k ≤ 82) :
    |x-n| ≤ 1.72e-32*n ∧ (0 < n → |x-n| < 2e-32*n) := by
  have hs := (h.bound hk).trans (mul_le_mul_of_nonneg_right (parse_limit hk) (Nat.cast_nonneg n))
  exact ⟨hs,fun hn => hs.trans_lt (mul_lt_mul_of_pos_right (by norm_num) (by positivity))⟩

theorem Parse.signed (h : Parse k n x) (hk : k ≤ 82) (neg : Bool) :
    |(if neg then -x else x) - (if neg then -(n:ℝ) else n)| ≤ 1.72e-32*n := by
  cases neg
  · exact (h.accuracy hk).1
  simp only [if_true,neg_sub_neg,abs_sub_comm (n:ℝ)]
  exact (h.accuracy hk).1

theorem Parse.relative (h : Parse k n x) (hk : k ≤ 82) :
    Relative 1.72e-32 (n:ℝ) x := by
  by_cases hn : n=0
  · subst n
    rw [h.small (by decide)]
    exact (Relative.base _).weaken (by norm_num)
  apply Relative.of_pct (by exact_mod_cast hn)
  rw [abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n)]
  exact (h.accuracy hk).1

end Wits.Gaussian.V14.Interpolation.Bernstein.Round

end
end

-- V14NewGramBernsteinNormal 9df50678c504fb2d46ec8153831ab78fb6858a521f087493746f57d01e9ad048
section
open Finset Real
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Arithmetic
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option Elab.async false
open Round
variable {x y z t e : ℝ}

def unit : ℝ := 1/√(2*π)
def normal (x : ℝ) := unit * exp (-x*x/2)
def coefficient : ℝ := 0.39894228040143267793994605993438187

theorem coefficient_close : Relative 1e-31 unit coefficient := by
  have hp : 0 < 2*π := by positivity
  have h₁ : |(coefficient*√(2*π))^2-1| ≤ 1e-31 := by
    rw [mul_pow,sq_sqrt hp.le]
    have h := abs_le.mp literal_pi
    unfold literal at h
    unfold coefficient
    exact abs_le.mpr (by constructor <;> linarith only [h.1,h.2])
  have h₂ : 0 ≤ coefficient*√(2*π) := by unfold coefficient;positivity
  have h₃ : |coefficient*√(2*π)-1| ≤ 1e-31 := by
    refine le_trans (le_mul_of_one_le_right (abs_nonneg _)
      (show 1 ≤ |coefficient*√(2*π)+1| by
        exact le_trans (by linarith only [h₂]) (le_abs_self _))) ?_
    rw [← abs_mul,show ∀ a : ℝ, (a-1)*(a+1)=a^2-1 by intro a;ring]
    exact h₁
  have h₄ := Relative.single h₃ unit
  rw [show unit*(coefficient*√(2*π))=coefficient by
    unfold unit;field_simp [ne_of_gt (sqrt_pos.mpr hp)]] at h₄
  exact h₄

theorem Exp_approx (h : EqTrace x y) (ht : |t| ≤ 269) (hx : |x-t| ≤ 1e-30) :
    Relative 1.01e-27 (exp t) y := by
  have h₁ : |x| ≤ 270 := (transport hx ht).trans (by norm_num)
  exact ((Relative.exp_shift hx (by norm_num)).compose
    (Relative.eqTrace h h₁)).weaken (by norm_num)

/-- The normalizing literal, exponent evaluation and last positive product. -/
def PhiTrace (x y : ℝ) :=
  ∃ c v a E : ℝ, Fl coefficient c ∧ Fl (-x*x) v ∧ Fl (v/2) a ∧
    EqTrace a E ∧ Relative 1e-34 (c*E) y

theorem PhiTrace.error (h : PhiTrace x y) (hx : |x| ≤ 23.01) :
    Relative 1.1e-27 (normal x) y := by
  obtain ⟨c,v,a,E,hc,hv,ha,hE,hy⟩ := h
  have h₁ : Relative 2e-34 coefficient c := by
    apply Relative.of_pct (by norm_num [coefficient])
    have hc' : |coefficient| = coefficient := abs_of_pos (by norm_num [coefficient])
    exact (hc.err hc'.le).trans (by rw [hc'];norm_num [coefficient])
  have h₂ := coefficient_close.compose h₁
  have h₃ := mul_bound (show |-x| ≤ 23.01 by rwa [abs_neg]) hx
  have h₄ : |-x*x/2| ≤ 269 := div_bound h₃ (by norm_num) (by norm_num)
  have h₅ := hv.err h₃
  have h₆ : |v/2| ≤ 270 := div_bound (transport h₅ h₃) (by norm_num) (by norm_num)
  have h₇ : |a-(-x*x/2)| ≤ 1e-30 :=
    (Round.chain (ha.err h₆) (quot_bound (B:=1e-31) h₅ (by norm_num) (by norm_num))).trans
      (by norm_num)
  exact ((h₂.mul (Exp_approx hE h₄ h₇)).compose hy).weaken (by norm_num)

theorem normal_shift (hx : |x| ≤ z) (hy : |y| ≤ z) (he : |y-x| ≤ e)
    (hu : z*e ≤ 0.001) : Relative (1.01*(z*e)) (normal x) (normal y) := by
  have h₁ : |-y*y/2-(-x*x/2)| ≤ z*e := by
    rw [show -y*y/2-(-x*x/2)=-(y+x)*(y-x)/2 by ring]
    apply div_bound (mul_bound (show |-(y+x)| ≤ z+z by rw [abs_neg];exact binary_sum hy hx)
      he) (by norm_num)
    exact le_of_eq (by ring)
  have h₂ := (Relative.base unit).mul (Relative.exp_shift h₁ hu)
  rwa [zero_add] at h₂

end Wits.Gaussian.V14.Interpolation.Bernstein.Arithmetic

end
end

-- V14NewGramBernsteinAccumulate 69f266862fa552fdd738e05fa5e575bc0f14a327387402f35831faff5ab87558
section
open Finset
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Arithmetic
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000
set_option Elab.async false
open Round
variable {t u eps r x y z A : ℝ} {n : ℕ} {f a B : ℕ → ℝ}

theorem shift (ht : 0 ≤ t) (he : 0 ≤ eps) (hu : t+eps < 1) :
    eps*(1+loss t) + loss t ≤ loss (t+eps) := by
  have h : 0 < 1-t := by linarith
  have e : eps*(1+loss t) + loss t = (t+eps)/(1-t) := by
    unfold loss
    field_simp
    ring
  rw [e]
  exact div_le_div_of_nonneg_left (add_nonneg ht he) (sub_pos.mpr hu) (by linarith)

theorem round_again (ht : 0 ≤ t) (he : 0 ≤ eps) (hu : t+eps < 1)
    (hA : |x| ≤ A) (hr : eps*|x|+r ≤ eps*A)
    (h : |y-x| ≤ loss t*A) (hy : |z-y| ≤ eps*|y|+r) :
    |z-x| ≤ loss (t+eps)*A := by
  have hs := mul_le_mul_of_nonneg_left (transport h le_rfl) he
  refine (Round.chain hy h).trans ?_
  linarith only [hr,hs,mul_le_mul_of_nonneg_right
    (shift ht he hu) ((abs_nonneg x).trans hA)]

/-- Each addition rounds with a relative allowance and possibly an absolute
    allowance.  Nonzero absolute errors are charged to slack in the chosen
    nonnegative per-summand envelopes. -/
def Adds (n : ℕ) (eps r : ℝ) (a : ℕ → ℝ) (z : ℝ) :=
  ∃ b : ℕ → ℝ, b 0 = 0 ∧ b n = z ∧
    ∀ i < n, |b (i+1) - (b i + a i)| ≤ eps*|b i + a i|+r

theorem Adds.error (h : Adds n eps r a z)
    (ht : 0 ≤ t) (he : 0 ≤ eps) (hu : t+n*eps < 1)
    (hA : ∀ i < n, |f i| ≤ B i) (hr : ∀ i < n, eps*|f i|+r ≤ eps*B i)
    (ha : ∀ i < n, |a i-f i| ≤ loss t*B i) :
    |z-∑ i ∈ range n, f i| ≤ loss (t+n*eps) * ∑ i ∈ range n, B i := by
  obtain ⟨b,hb,rfl,hs⟩ := h
  have aux (k : ℕ) (hk : k ≤ n) :
      |b k - ∑ i ∈ range k, f i| ≤ loss (t+k*eps) * ∑ i ∈ range k, B i := by
    induction k with
    | zero => simp [hb]
    | succ k ih =>
      have hi : k < n := hk
      have ht' : t ≤ t+k*eps := le_add_of_nonneg_right (by positivity)
      have hu' : t+k*eps+eps < 1 := by
        have hkn : (k:ℝ)+1 ≤ n := by exact_mod_cast hk
        linarith only [hu,mul_le_mul_of_nonneg_right hkn he]
      have hw : |∑ i ∈ range k, f i| ≤ ∑ i ∈ range k, B i :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hj =>
          hA i (lt_trans (mem_range.mp hj) hi))
      rw [sum_range_succ,sum_range_succ,Nat.cast_succ,
        show t+((k:ℝ)+1)*eps = t+k*eps+eps by ring]
      apply round_again (ht.trans ht') he hu' _ _ _ (hs k hi)
      · exact (abs_add_le _ _).trans (add_le_add hw (hA k hi))
      · have hv := (abs_add_le _ (f k)).trans (add_le_add hw le_rfl)
        linarith only [hr k hi,mul_le_mul_of_nonneg_left hv he]
      rw [show b k + a k - ((∑ i ∈ range k, f i) + f k) =
        (b k - ∑ i ∈ range k, f i) + (a k-f k) by ring,mul_add]
      exact (abs_add_le _ _).trans (add_le_add (ih (by omega))
        ((ha k hi).trans (mul_le_mul_of_nonneg_right
          (loss_mono ht' (by linarith)) ((abs_nonneg _).trans (hA k hi)))))
  exact aux n le_rfl

end Wits.Gaussian.V14.Interpolation.Bernstein.Arithmetic

end
end

-- V14NewGramBernsteinEnvelope 728b92b01bc771fdda41e71ec9f2075344eb6b7b4e2d81ad7bd538fce2ce7f8f
section
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Arithmetic
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option Elab.async false
open Round
variable {t s eps A B x y z u v : ℝ}

theorem losses (ht : 0 ≤ t) (hs : 0 ≤ s) (hu : t+s < 1) :
    loss t * (loss s + 1) + loss s ≤ loss (t+s) := by
  have h₁ : 0 < 1-t := by linarith
  have h₂ : 0 < 1-s := by linarith
  have hh : loss t * (loss s + 1) + loss s + 1 = 1/((1-t)*(1-s)) := by
    unfold loss
    field_simp
    ring
  have he : loss (t+s)+1 = 1/(1-(t+s)) := by
    unfold loss
    field_simp [show 1-(t+s) ≠ 0 by linarith]; ring
  have h : 1/((1-t)*(1-s)) ≤ 1/(1-(t+s)) :=
    div_le_div_of_nonneg_left zero_le_one (by linarith)
      (by linarith only [mul_nonneg ht hs])
  linarith only [h,hh,he]

structure Bound (t A x y : ℝ) : Prop where
  lower : 0 ≤ t
  upper : t < 1
  size : |x| ≤ A
  error : |y-x| ≤ loss t*A

def Rounded (eps x y : ℝ) := |y-x| ≤ eps*|x|+Tiny

theorem Bound.base (h : |x| ≤ A) : Bound 0 A x x :=
  ⟨le_rfl,zero_lt_one,h,by simp [loss]⟩

theorem Bound.mono (h : Bound t A x y) (ht : t ≤ s) (hu : s < 1)
    (ha : A ≤ B) : Bound s B x y :=
  ⟨h.lower.trans ht, hu, h.size.trans ha, h.error.trans
    (mul_le_mul (loss_mono ht hu) ha ((abs_nonneg x).trans h.size)
      (loss_nonneg (h.lower.trans ht) hu))⟩

theorem Bound.add (h : Bound t A x y) (k : Bound t B u v) :
    Bound t (A+B) (x+u) (y+v) := by
  refine ⟨h.lower,h.upper,(abs_add_le _ _).trans (add_le_add h.size k.size),?_⟩
  rw [show y+v-(x+u) = (y-x)+(v-u) by ring,mul_add]
  exact (abs_add_le _ _).trans (add_le_add h.error k.error)

theorem Bound.mul (h : Bound t A x y) (k : Bound s B u v) (hu : t+s < 1) :
    Bound (t+s) (A*B) (x*u) (y*v) := by
  have h₁ := mul_bound h.error (transport k.error k.size)
  have h₂ := mul_bound h.size k.error
  refine ⟨add_nonneg h.lower k.lower,hu,mul_bound h.size k.size,?_⟩
  rw [show y*v-(x*u) = (y-x)*v + x*(v-u) by ring]
  refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  have hp := mul_nonneg ((abs_nonneg x).trans h.size) ((abs_nonneg u).trans k.size)
  linarith only [mul_le_mul_of_nonneg_right (losses h.lower k.lower hu) hp]

theorem slack (he : 1e-34 ≤ eps) (h : |x|+1e-155 ≤ A) :
    eps*|x|+Tiny ≤ eps*A := by
  linarith only [tiny_le,he,mul_le_mul_of_nonneg_left h (show 0 ≤ eps by linarith)]

theorem Bound.round (h : Bound t A x y) (hz : Rounded eps y z)
    (he : 1e-34 ≤ eps) (hu : t+eps < 1) (hb : |x|+1e-155 ≤ A) :
    Bound (t+eps) A x z :=
  ⟨add_nonneg h.lower (by linarith), hu, h.size,
    round_again h.lower (by linarith) hu h.size (slack he hb) h.error hz⟩

end Wits.Gaussian.V14.Interpolation.Bernstein.Arithmetic

end
end

-- V14NewGramBernsteinObservation 49235e596d1c31364198500ca49fadcecda7d2bb982304d5717952a1adac5b81
section
open Finset
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Arithmetic
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000
set_option Elab.async false
open Round
variable {ι : Type} {s : Finset ι} {z w f g : ι → ℝ}
variable {A B v vh x xh y yh p dz a b : ℝ}

def slope (x y : ℝ) := y + x*y^2/2

theorem noise (hx : |xh-x| ≤ dz) (hy : |yh-y| ≤ p) :
    |(-xh-yh)-(-x-y)| ≤ p+dz := by
  rw [show (-xh-yh)-(-x-y) = (y-yh)+(x-xh) by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rwa [abs_sub_comm]
  rwa [abs_sub_comm]

theorem square_error (hv : |vh-v| ≤ p+dz) (h₁ : |v| ≤ b) (h₂ : |vh| ≤ b) :
    |vh^2-v^2| ≤ 2*(p+dz)*b := by
  rw [show vh^2-v^2 = (vh-v)*(vh+v) by ring]
  exact (mul_bound hv ((abs_add_le _ _).trans (add_le_add h₂ h₁))).trans_eq (show (p+dz)*(b+b) = 2*(p+dz)*b by ring)

theorem slope_error (hx : |xh-x| ≤ dz)
    (hv : |vh-v| ≤ p+dz) (h₁ : |v| ≤ b) (h₂ : |vh| ≤ b) :
    |slope xh vh - slope x v| ≤ p+dz + dz*b^2/2 + (p+dz)*b*|x| := by
  have hu : |vh^2| ≤ b^2 := by
    simpa only [sq] using mul_bound h₂ h₂
  have h₃ := mul_bound hx hu
  have h₄ := mul_bound (show |x| ≤ |x| from le_rfl) (square_error hv h₁ h₂)
  have h₅ := (abs_add_le _ _).trans (add_le_add h₃ h₄)
  rw [show slope xh vh - slope x v =
    (vh-v)+((xh-x)*vh^2+x*(vh^2-v^2))/2 by unfold slope;ring]
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [hv,h₅]

theorem affine_sum (hw : ∀ i ∈ s, 0 ≤ w i)
    (hM : ∑ i ∈ s, w i ≤ 1.01) (hT : ∑ i ∈ s, w i*|z i| ≤ 0.81)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hf : ∀ i ∈ s, f i ≤ A+B*|z i|) :
    ∑ i ∈ s, w i*f i ≤ A*1.01+B*0.81 := by
  refine le_trans (b:=∑ i ∈ s, (A*w i + B*(w i*|z i|))) (sum_le_sum ?_) ?_
  · intro i hi
    exact (mul_le_mul_of_nonneg_left (hf i hi) (hw i hi)).trans_eq (by ring)
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left hM ha) (mul_le_mul_of_nonneg_left hT hb)

theorem affine_error (hw : ∀ i ∈ s, 0 ≤ w i)
    (hM : ∑ i ∈ s, w i ≤ 1.01) (hT : ∑ i ∈ s, w i*|z i| ≤ 0.81)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hf : ∀ i ∈ s, |g i-f i| ≤ A+B*|z i|) :
    |(∑ i ∈ s, w i*g i) - ∑ i ∈ s, w i*f i| ≤ A*1.01+B*0.81 := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (affine_sum hw hM hT ha hb hf))
  exact sum_le_sum fun i hi => by rw [← mul_sub,abs_mul,abs_of_nonneg (hw i hi)]

def gr (p dz a : ℝ) := (p+dz)*(1.01+46.1*0.81) + dz*1.01*46.1^2/2 +
  a*(46.1*1.01 + 46.1^2*0.81/2)
def cr (p dz a : ℝ) := 2*(p+dz)*46.1*1.01 + a*46.1^2*1.01

structure Mesh (s : Finset ι) (w z zh e eh : ι → ℝ) (p dz : ℝ) : Prop where
  pos : ∀ i ∈ s, 0 ≤ w i
  mass : ∑ i ∈ s, w i ≤ 1.01
  moment : ∑ i ∈ s, w i*|z i| ≤ 0.81
  roundedMoment : ∑ i ∈ s, w i*|zh i| ≤ 0.81
  noise : ∀ i ∈ s, |zh i-z i| ≤ dz
  signal : ∀ i ∈ s, |eh i-e i| ≤ p+dz
  size : ∀ i ∈ s, |e i| ≤ 46.1
  roundedSize : ∀ i ∈ s, |eh i| ≤ 46.1

variable {zh e eh : ι → ℝ}
theorem Mesh.perturb (h : Mesh s w z zh e eh p dz) (hp : 0 ≤ p) (hd : 0 ≤ dz) :
    |(∑ i ∈ s, w i*slope (zh i) (eh i)) - ∑ i ∈ s, w i*slope (z i) (e i)| ≤
      (p+dz)*(1.01+46.1*0.81)+dz*1.01*46.1^2/2 ∧
    |(∑ i ∈ s, w i*(eh i)^2) - ∑ i ∈ s, w i*(e i)^2| ≤ 2*(p+dz)*46.1*1.01 := by
  have h₁ (i) (hi : i ∈ s) :=
    slope_error (h.noise i hi) (h.signal i hi) (h.size i hi) (h.roundedSize i hi)
  constructor
  · exact (affine_error h.pos h.mass h.moment (by positivity) (by positivity) h₁).trans_eq
      (by ring)
  exact (weighted_diff h.pos (fun i hi => square_error (h.signal i hi)
    (h.size i hi) (h.roundedSize i hi))).trans (mul_le_mul_of_nonneg_left h.mass
      (by positivity))

end Wits.Gaussian.V14.Interpolation.Bernstein.Arithmetic

end
end

-- V14NewGramBernsteinDensity 3584d4aeec6a43a55c34bffbab643b5016fb504f583317c19184bfa0f6202daa
section
open Finset
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Arithmetic
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000
set_option Elab.async false
open Round
variable {N m : ℕ} {t eps d n dz y delta : ℝ} {w z zh : ℕ → ℝ}

def pre (eps delta : ℝ) := (257+7)*eps + delta
def densityCost (N : ℕ) (eps delta : ℝ) := (257+8+48*(N:ℝ))*eps + delta

/-- One observation, with m retained terms listed in accumulation order.
    Positive density summation incurs only relative errors. Both signed
    multiplications and the signed numerator sum allow subnormals. -/
def DensityTrace (m : ℕ) (eps delta : ℝ) (w zh : ℕ → ℝ) (d n : ℝ) :=
  ∃ a b : ℕ → ℝ, (∀ i < m, Factors (pre eps delta) (a i)) ∧
    (∀ i < m, |b i - w i*a i*zh i| ≤ eps*|w i*a i*zh i|+Tiny) ∧
    Adds m eps 0 (fun i => w i*a i) d ∧ Adds m eps Tiny b n

theorem charge {w z : ℝ} (he : 1e-34 ≤ eps)
    (hw : 1e-143 ≤ w) (hz : |z| ≤ 23.009) :
    |w*z| ≤ 23.01*w ∧ eps*|w*z|+Tiny ≤ eps*(23.01*w) := by
  have h : |w*z| ≤ 23.009*w := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ w by linarith),mul_comm]
    exact mul_le_mul_of_nonneg_right hz (by linarith)
  refine ⟨by linarith,?_⟩
  have hu := mul_le_mul he hw (by norm_num) (by linarith)
  linarith only [tiny_le,hu,mul_le_mul_of_nonneg_left h (show 0 ≤ eps by linarith)]

theorem density_trace (he : 1e-34 ≤ eps) (hd : 0 ≤ delta)
    (hm : m ≤ 48*N) (ht : densityCost N eps delta < 1)
    (hw : ∀ i < m, 1e-143 ≤ w i) (hz : ∀ i < m, |zh i| ≤ 23.009)
    (htr : DensityTrace m eps delta w zh d n) :
    |d - ∑ i ∈ range m, w i| ≤ loss (densityCost N eps delta) * ∑ i ∈ range m, w i ∧
    |n - ∑ i ∈ range m, w i*zh i| ≤
      loss (densityCost N eps delta) * (23.01 * ∑ i ∈ range m, w i) := by
  obtain ⟨a,b,hf,hb,hd₁,hn₁⟩ := htr
  have he' : 0 ≤ eps := by linarith
  have hw' (i) (hi : i<m) : 0 ≤ w i := by linarith only [hw i hi]
  have hp : 0 ≤ pre eps delta := by unfold pre; positivity
  have hc : pre eps delta+eps+(m:ℝ)*eps ≤ densityCost N eps delta := by
    have h₁ : (m:ℝ) ≤ 48*N := by exact_mod_cast hm
    unfold pre densityCost
    linarith only [mul_le_mul_of_nonneg_right h₁ he']
  have hv : pre eps delta + eps < 1 := by
    linarith only [show 0 ≤ m*eps by positivity,hc,ht]
  have hs : pre eps delta < 1 := by linarith
  have hwgt (i) (hi : i < m) : |w i*a i-w i| ≤ loss (pre eps delta)*w i := by
    rw [show w i*a i-w i = (a i-1)*w i by ring,abs_mul,abs_of_nonneg (hw' i hi)]
    exact mul_le_mul_of_nonneg_right ((hf i hi).error hs) (hw' i hi)
  have h₀ : 0 ≤ ∑ i ∈ range m, w i := sum_nonneg fun i hi => hw' i (mem_range.mp hi)
  constructor
  · have hc' : pre eps delta+(m:ℝ)*eps ≤ densityCost N eps delta := by linarith
    have h := hd₁.error hp he' (hc'.trans_lt ht)
      (fun i hi => le_of_eq (abs_of_nonneg (hw' i hi)))
      (fun i hi => by rw [abs_of_nonneg (hw' i hi),add_zero]) hwgt
    exact h.trans (mul_le_mul_of_nonneg_right (loss_mono hc' ht) h₀)
  have ha (i) (hi : i < m) := charge he (hw i hi) (hz i hi)
  have hm' (i) (hi : i < m) :
      |b i-w i*zh i| ≤ loss (pre eps delta+eps)*(23.01*w i) := by
    apply round_again hp he' hv (ha i hi).1 (ha i hi).2 _ (hb i hi)
    rw [show w i*a i*zh i-w i*zh i = (a i-1)*(w i*zh i) by ring]
    exact mul_bound ((hf i hi).error hs) (ha i hi).1
  have h := hn₁.error (add_nonneg hp he') he' (hc.trans_lt ht)
    (fun i hi => (ha i hi).1) (fun i hi => (ha i hi).2) hm'
  rw [← mul_sum] at h
  exact h.trans (mul_le_mul_of_nonneg_right (loss_mono hc ht) (by positivity))

theorem observed_posterior (he : 1e-34 ≤ eps) (hd : 0 ≤ delta)
    (hm : m ≤ 48*N) (ht : densityCost N eps delta < 1)
    (hg : loss (densityCost N eps delta) < 1)
    (hp : beforeDiv (loss (densityCost N eps delta)) dz ≤ 0.01)
    (hw : ∀ i < m, 1e-143 ≤ w i) (hw₀ : 0 < ∑ i ∈ range m, w i)
    (hz : ∀ i < m, |z i| ≤ 23.01) (hh : ∀ i < m, |zh i| ≤ 23.009)
    (hzs : ∀ i < m, |zh i-z i| ≤ dz)
    (htr : DensityTrace m eps delta w zh d n)
    (hy : |y-n/d| ≤ eps*|n/d|+Tiny) :
    0 < d ∧ |y-(∑ i ∈ range m, w i*z i)/(∑ i ∈ range m, w i)| ≤
      post (loss (densityCost N eps delta)) eps dz := by
  obtain ⟨h₁,h₂⟩ := density_trace he hd hm ht hw hh htr
  have hw' (i) (hi : i ∈ range m) : 0 ≤ w i := by linarith only [hw i (mem_range.mp hi)]
  refine posterior hw₀ hg ((abs_sum_le_sum_abs _ _).trans (weighted_size hw'
    (fun i hi => hz i (mem_range.mp hi)))) h₁ ?_ he hp hy
  exact (Round.chain h₂ (weighted_diff hw' (fun i hi =>
    hzs i (mem_range.mp hi)))).trans_eq (by ring)

end Wits.Gaussian.V14.Interpolation.Bernstein.Arithmetic

end
end

-- V14NewGramBernsteinBudgets 64dcdc26823ebe6bdc6ca786a04632beeb1d238cb6d66dba89d24d0621f51778
section
open Finset
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Arithmetic
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option Elab.async false

def blocks (H : ℕ) := (46*H+128)/128
def rowCost (H : ℕ) (eps delta : ℝ) :=
  (257+128+(blocks H : ℝ)+20)*eps + delta

theorem blocks_cover (H : ℕ) : 46*H+1 ≤ blocks H * 128 ∧ (blocks H - 1)*128 < 46*H+1 := by
  unfold blocks
  omega

structure Book where
  n : ℕ
  H : ℕ
  eps : ℝ
  delta : ℝ
  dz : ℝ
  a : ℝ
  p : ℝ
  G : ℝ
  C : ℝ
  F : ℝ
  roomG : ℝ
  roomC : ℝ
  roomF : ℝ

def Book.t (b : Book) := densityCost b.n b.eps b.delta
def Book.r (b : Book) := rowCost b.H b.eps b.delta
def forceCharge (n : ℕ) (G C : ℝ) :=
  2*1.01*1.65*G + 2*((n:ℝ)-1)*0.08*1.34*C

/-- Check the arithmetic budgets with explicit residual margins. The
    observation terms alone do not include the effort or velocity errors. -/
structure Checked (b : Book) : Prop where
  eps : 1e-34 ≤ b.eps
  delta : 0 ≤ b.delta
  dz : 0 ≤ b.dz
  p : 0 ≤ b.p
  small : b.t < 1
  stable : loss b.t < 1
  ratio : beforeDiv (loss b.t) b.dz ≤ 0.01
  posterior : post (loss b.t) b.eps b.dz < b.p
  row : b.r < 1
  allowance : loss b.r < b.a
  gradient : gr b.p b.dz b.a + b.roomG < b.G
  cost : cr b.p b.dz b.a + b.roomC < b.C
  force : forceCharge b.n b.G b.C + b.roomF < b.F

def twelve : Book := ⟨12,132,5.5e-20,1e-18,4e-18,3e-17,
    2.4e-15,1.4e-13,3.2e-13,1.3e-12,1e-14,2e-14,7e-14⟩
def thirteen : Book := ⟨13,132,5.5e-20,1e-18,4e-18,3e-17,
    2.5e-15,1.5e-13,3.5e-13,2.1e-12,1e-14,2e-14,5e-13⟩
def pin : Book := ⟨13,168,1e-34,1e-24,2e-26,2e-24,
    6e-23,2e-20,2e-20,1e-18,1e-20,1e-20,8e-19⟩

theorem check_twelve : Checked twelve := by
  constructor <;> norm_num [twelve, Book.t, Book.r, densityCost, rowCost, blocks,
    loss, beforeDiv, post, gr, cr, forceCharge]

theorem check_thirteen : Checked thirteen := by
  constructor <;> norm_num [thirteen, Book.t, Book.r, densityCost, rowCost, blocks,
    loss, beforeDiv, post, gr, cr, forceCharge]

theorem check_pin : Checked pin := by
  constructor <;> norm_num [pin, Book.t, Book.r, densityCost, rowCost, blocks,
    loss, beforeDiv, post, gr, cr, forceCharge]

theorem Checked.observed {b : Book} (h : Checked b) {m : ℕ}
    {d n y : ℝ} {w z zh : ℕ → ℝ} (hm : m ≤ 48*b.n)
    (hw : ∀ i < m, 1e-143 ≤ w i) (hw₀ : 0 < ∑ i ∈ range m, w i)
    (hz : ∀ i < m, |z i| ≤ 23.01) (hh : ∀ i < m, |zh i| ≤ 23.009)
    (hzs : ∀ i < m, |zh i-z i| ≤ b.dz)
    (htr : DensityTrace m b.eps b.delta w zh d n)
    (hy : |y-n/d| ≤ b.eps*|n/d|+Tiny) :
    0 < d ∧ |y-(∑ i ∈ range m, w i*z i)/(∑ i ∈ range m, w i)| < b.p := by
  obtain ⟨hd,hy'⟩ := observed_posterior h.eps h.delta hm h.small h.stable
    h.ratio hw hw₀ hz hh hzs htr hy
  exact ⟨hd,hy'.trans_lt h.posterior⟩

end Wits.Gaussian.V14.Interpolation.Bernstein.Arithmetic

end
end

-- V14NewGramBernsteinCell ec6a33ad1dd9406077f022ee0a70fb03e80cd60ee56a01746c034aaad0e08ea7
section
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Arithmetic
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option Elab.async false
open Round
variable {eps delta z e w W G C : ℝ}

def rowBase (eps delta : ℝ) := (257+20)*eps+delta
def weightCost (eps delta : ℝ) := (257+8)*eps+delta
def chargeG (w z : ℝ) := w*(46.1+46.1^2/2*|z|)
def chargeC (w : ℝ) := w*46.1^2

/-- Arithmetic trace for a single retained observation in one row. W, A,
    C and G are normalized by H. The true e here is formed from the already
    perturbed noise and posterior before rounding their difference. -/
def Cell (eps delta w z e G C : ℝ) :=
  ∃ r E A Z U V : ℝ, Factors (weightCost eps delta) r ∧ Rounded eps e E ∧
    Rounded eps (w*r*E) A ∧ Rounded eps (A*E) C ∧
    Rounded eps (z/2) Z ∧ Rounded eps (Z*E) U ∧
    Rounded eps (1+U) V ∧ Rounded eps (A*V) G

theorem sizeG (hw : 1e-143 ≤ w) (he : |e| ≤ 46.05) (z : ℝ) :
    |w*slope z e|+1e-155 ≤ chargeG w z := by
  have hh := mul_bound (show |z| ≤ |z| from le_rfl)
    (show |e^2| ≤ 46.05^2 by simpa only [sq] using mul_bound he he)
  have h : |slope z e|+0.01 ≤ 46.1+46.1^2/2*|z| := by
    unfold slope
    have h₀ := abs_add_le e (z*e^2/2)
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at h₀
    linarith only [hh,h₀,he,abs_nonneg z]
  rw [chargeG,abs_mul,abs_of_nonneg (show 0 ≤ w by linarith)]
  linarith only [hw,mul_le_mul_of_nonneg_left h (show 0 ≤ w by linarith)]

theorem sizeC (hw : 1e-143 ≤ w) (he : |e| ≤ 46.05) :
    |w*e^2|+1e-155 ≤ chargeC w := by
  rw [chargeC,abs_mul,abs_of_nonneg (show 0 ≤ w by linarith)]
  have h : |e^2| ≤ 46.05^2 := by simpa only [sq] using mul_bound he he
  linarith only [hw,mul_le_mul_of_nonneg_left h (show 0 ≤ w by linarith)]

theorem Cell.errors (h : Cell eps delta w z e G C)
    (he : 1e-34 ≤ eps) (hd : 0 ≤ delta) (hu : rowBase eps delta < 1)
    (hw : 1e-143 ≤ w) (hv : |e| ≤ 46.05) :
    Bound (rowBase eps delta) (chargeG w z) (w*slope z e) G ∧
    Bound (rowBase eps delta) (chargeC w) (w*e^2) C := by
  obtain ⟨r,E,A,Z,U,V,hr,hE,hA,hC,hZ,hU,hV,hG⟩ := h
  unfold rowBase at *
  unfold weightCost at *
  have hw' : 0 ≤ w := by linarith only [hw]
  have hw₀ : |w| ≤ w := le_of_eq (abs_of_nonneg hw')
  have h₀ : Bound ((257+8)*eps+delta) w w (w*r) := by
    refine ⟨by linarith,by linarith,hw₀,?_⟩
    rw [show w*r-w = (r-1)*w by ring]
    exact mul_bound (hr.error (by linarith)) hw₀
  have h₁ := (Bound.base (show |e| ≤ 46.09 by linarith only [hv])).round
    hE he (by linarith) (by linarith only [hv])
  have h₂ := (h₀.mul h₁ (by linarith)).round hA he (by linarith)
    (by linarith only [hw,mul_bound hw₀ hv])
  constructor
  · have hz : |z/2| = |z|/2 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have h₃ := (Bound.base (show |z/2| ≤ |z|/2+1e-6 by linarith only [hz])).round
      hZ he (by linarith) (by linarith only [hz])
    have hh : |z/2*e|+1e-155 ≤ (|z|/2+1e-6)*46.09 := by
      linarith only [mul_bound hz.le hv,abs_nonneg z]
    have h₄ := (h₃.mul h₁ (by linarith)).round hU he (by linarith) hh
    have h₅ := ((Bound.base (show |(1:ℝ)| ≤ 1 by norm_num)).mono
      h₄.lower h₄.upper le_rfl).add h₄
    have h₆ := h₅.round hV he (by linarith)
      (by linarith only [hh,abs_add_le 1 (z/2*e),abs_one (α:=ℝ)])
    have h₇ := h₂.mul h₆ (by linarith)
    rw [show w*e*(1+z/2*e) = w*slope z e by unfold slope;ring] at h₇
    have h₈ : w*46.09*(1+(|z|/2+1e-6)*46.09) ≤ chargeG w z := by
      unfold chargeG
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith only [abs_nonneg z]) hw'
    exact ((h₇.mono le_rfl h₇.upper h₈).round hG he (by linarith)
      (sizeG hw hv z)).mono (by linarith) hu le_rfl
  have h₃ := h₂.mul h₁ (by linarith)
  rw [show w*e*e = w*e^2 by ring] at h₃
  have h₄ : w*46.09*46.09 ≤ chargeC w := by
    unfold chargeC
    linarith only [hw']
  exact ((h₃.mono le_rfl h₃.upper h₄).round hC he (by linarith)
    (sizeC hw hv)).mono (by linarith) hu le_rfl

end Wits.Gaussian.V14.Interpolation.Bernstein.Arithmetic

end
end

-- V14NewGramBernsteinBlock 7248e37f84e4a0f9d394c0efd54e9a6eb5adc591c0e4d5762e9c5ebcc9b19ffb
section
open Finset
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Arithmetic
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option Elab.async false

/-- Traversal of the retained terms. Empty blocks performing an exact
    addition of zero can be omitted. The traversal identity is required for
    every real-valued function, independently of the row being computed. -/
structure Traversal {ι : Type} (s : Finset ι) (H : ℕ) where
  count : ℕ
  length : ℕ → ℕ
  key : ℕ → ℕ → ι
  outer : count ≤ blocks H
  inner : ∀ j < count, 1 ≤ length j ∧ length j ≤ 128
  valid : ∀ j < count, ∀ i < length j, key j i ∈ s
  partition : ∀ f : ι → ℝ, (∑ j ∈ range count, ∑ i ∈ range (length j), f (key j i)) =
    ∑ i ∈ s, f i

variable {ι : Type} {s : Finset ι} {b : Book} {x : ℝ} {A f a : ι → ℝ}

def BlockSum (b : Book) (q : Traversal s b.H) (a : ι → ℝ) (x : ℝ) :=
  ∃ v : ℕ → ℝ, (∀ j < q.count, Adds (q.length j) b.eps Tiny (fun i => a (q.key j i)) (v j)) ∧
    Adds q.count b.eps Tiny v x

theorem Checked.eps_nonneg (h : Checked b) : 0 ≤ b.eps := by linarith only [h.eps]
theorem Checked.base_nonneg (h : Checked b) : 0 ≤ rowBase b.eps b.delta := by
  unfold rowBase
  linarith only [h.eps,h.delta]

theorem Checked.base_lt (h : Checked b) : rowBase b.eps b.delta < 1 := by
  have h₁ := h.row
  unfold Book.r rowCost at h₁
  unfold rowBase
  linarith only [h₁,h.eps,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (blocks b.H)) h.eps_nonneg]

theorem Checked.allow_nonneg (h : Checked b) : 0 ≤ b.a := by
  apply le_trans _ h.allowance.le
  apply loss_nonneg _ h.row
  unfold Book.r rowCost
  have := h.eps_nonneg
  have := h.delta
  positivity

theorem BlockSum.error {q : Traversal s b.H} (h : BlockSum b q a x) (hb : Checked b)
    (ha : ∀ i ∈ s, Bound (rowBase b.eps b.delta) (A i) (f i) (a i))
    (hs : ∀ i ∈ s, |f i|+1e-155 ≤ A i) :
    |x-∑ i ∈ s, f i| ≤ b.a * ∑ i ∈ s, A i := by
  obtain ⟨v,hv,hx⟩ := h
  let t := rowBase b.eps b.delta
  let u := t+128*b.eps
  have he := hb.eps_nonneg
  have ht : 0 ≤ t := hb.base_nonneg
  have hu : 0 ≤ u := by unfold u;positivity
  have hh : u + q.count*b.eps ≤ b.r := by
    have hh' : (q.count:ℝ) ≤ blocks b.H := by exact_mod_cast q.outer
    unfold u t rowBase Book.r rowCost
    linarith only [mul_le_mul_of_nonneg_right hh' he]
  have hk : u + q.count*b.eps < 1 := hh.trans_lt hb.row
  have hu' : u < 1 := by linarith only [hk,mul_nonneg (Nat.cast_nonneg q.count) he]
  let S : (ι → ℝ) → ℕ → ℝ := fun F j => ∑ i ∈ range (q.length j), F (q.key j i)
  have h₀ (j) (hj : j < q.count) : |S f j|+1e-155 ≤ S A j := by
    have h₁ : (1:ℝ) ≤ q.length j := by exact_mod_cast (q.inner j hj).1
    have h₂ := sum_le_sum (s:=range (q.length j)) fun i hi =>
      hs _ (q.valid j hj i (mem_range.mp hi))
    rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at h₂
    exact le_trans (add_le_add (abs_sum_le_sum_abs _ _) (by linarith only [h₁])) h₂
  have h₁ (j) (hj : j < q.count) : |S f j| ≤ S A j := by linarith only [h₀ j hj]
  have h₂ (j) (hj : j < q.count) : |v j-S f j| ≤ loss u*S A j := by
    have hi : t + q.length j*b.eps ≤ u := by
      have h' : (q.length j:ℝ) ≤ 128 := by exact_mod_cast (q.inner j hj).2
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h' he)
    refine le_trans ((hv j hj).error ht he (hi.trans_lt hu')
      (f:=fun i => f (q.key j i)) (B:=fun i => A (q.key j i))
      (fun i hi => (ha _ (q.valid j hj i hi)).size)
      (fun i hi => slack hb.eps (hs _ (q.valid j hj i hi)))
      (fun i hi => (ha _ (q.valid j hj i hi)).error)) ?_
    exact mul_le_mul_of_nonneg_right (loss_mono hi hu') ((abs_nonneg _).trans (h₁ j hj))
  have hx' := hx.error hu he hk h₁ (fun j hj => slack hb.eps (h₀ j hj)) h₂
  unfold S at hx'
  rw [q.partition f,q.partition A] at hx'
  exact hx'.trans (mul_le_mul_of_nonneg_right
    ((loss_mono hh hb.row).trans hb.allowance.le) (sum_nonneg fun i hi =>
      (abs_nonneg _).trans (ha i hi).size))

end Wits.Gaussian.V14.Interpolation.Bernstein.Arithmetic

end
end

-- V14NewGramBernsteinRows 5d044163dd8d830fe1d1250ece7913288cc94d4f914467a77a745b131de849bb
section
open Finset
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Arithmetic
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option Elab.async false
open Round

def Supported (b : Book) := b = twelve ∨ b = thirteen ∨ b = pin

variable {ι : Type} {s : Finset ι} {b : Book} {G C x y : ℝ}
variable {w z zh e eh h hh : ι → ℝ}

theorem Supported.check (hb : Supported b) : Checked b := by
  rcases hb with rfl|rfl|rfl
  · exact check_twelve
  · exact check_thirteen
  exact check_pin

theorem Supported.small (hb : Supported b) : b.p+b.dz ≤ 0.03 := by
  rcases hb with rfl|rfl|rfl <;> norm_num [twelve,thirteen,pin]

def Observed (b : Book) (x y : ℝ) :=
  ∃ (m : ℕ) (w z zh : ℕ → ℝ) (d n : ℝ), m ≤ 48*b.n ∧
    (∀ i < m, 1e-143 ≤ w i) ∧ 0 < (∑ i ∈ range m, w i) ∧
    (∀ i < m, |z i| ≤ 23.01) ∧ (∀ i < m, |zh i| ≤ 23.009) ∧
    (∀ i < m, |zh i-z i| ≤ b.dz) ∧
    DensityTrace m b.eps b.delta w zh d n ∧ Rounded b.eps (n/d) y ∧
    x = (∑ i ∈ range m, w i*z i)/(∑ i ∈ range m, w i)

theorem Observed.bounds (ho : Observed b x y) (hb : Supported b) :
    |x| ≤ 23.01 ∧ |y-x| < b.p := by
  obtain ⟨m,w,z,zh,d,n,hm,hw,hw₀,hz,hz',hd,ht,hy,rfl⟩ := ho
  refine ⟨?_,(hb.check.observed hm hw hw₀ hz hz' hd ht hy).2⟩
  rw [abs_div,abs_of_pos hw₀,div_le_iff₀ hw₀]
  exact (abs_sum_le_sum_abs _ _).trans (weighted_size
    (fun i hi => by linarith only [hw i (mem_range.mp hi)])
    (fun i hi => hz i (mem_range.mp hi)))

def RowTrace (b : Book) (s : Finset ι) (w zh eh : ι → ℝ) (G C : ℝ) :=
  ∃ (q : Traversal s b.H) (g c : ι → ℝ),
    (∀ i ∈ s, Cell b.eps b.delta (w i) (zh i) (eh i) (g i) (c i)) ∧
    BlockSum b q g G ∧ BlockSum b q c C

theorem RowTrace.errors (ht : RowTrace b s w zh eh G C) (hb : Supported b)
    (hm : Mesh s w z zh e eh b.p b.dz)
    (hw : ∀ i ∈ s, 1e-143 ≤ w i) (he : ∀ i ∈ s, |eh i| ≤ 46.05) :
    |G - ∑ i ∈ s, w i*slope (z i) (e i)| ≤ gr b.p b.dz b.a ∧
    |C - ∑ i ∈ s, w i*(e i)^2| ≤ cr b.p b.dz b.a := by
  obtain ⟨q,g,c,hc,hg,hk⟩ := ht
  have h := hb.check
  have h₁ (i) (hi : i ∈ s) := (hc i hi).errors h.eps h.delta h.base_lt (hw i hi) (he i hi)
  obtain ⟨h₂,h₃⟩ := hm.perturb h.p h.dz
  constructor
  · have h₄ := hg.error h (fun i hi => (h₁ i hi).1)
      (fun i hi => sizeG (hw i hi) (he i hi) (zh i))
    have h₅ := affine_sum hm.pos hm.mass hm.roundedMoment
      (A:=46.1) (B:=46.1^2/2) (by norm_num) (by norm_num)
      (f:=fun i => 46.1+46.1^2/2*|zh i|) (fun _ _ => le_rfl)
    have h₆ := h₄.trans (mul_le_mul_of_nonneg_left h₅ h.allow_nonneg)
    exact (Round.chain h₆ h₂).trans_eq (by unfold gr;ring)
  have h₄ := hk.error h (fun i hi => (h₁ i hi).2)
    (fun i hi => sizeC (hw i hi) (he i hi))
  unfold chargeC at h₄
  rw [← sum_mul] at h₄
  have h₅ := h₄.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hm.mass (by norm_num)) h.allow_nonneg)
  exact (Round.chain h₅ h₃).trans_eq (by unfold cr;ring)

def err (z h : ι → ℝ) (i : ι) := -z i-h i

structure Row (b : Book) (s : Finset ι) (w z zh h hh : ι → ℝ) (G C : ℝ) : Prop where
  lower : ∀ i ∈ s, 1e-143 ≤ w i
  mass : ∑ i ∈ s, w i ≤ 1.01
  moment : ∑ i ∈ s, w i*|z i| ≤ 0.81
  roundedMoment : ∑ i ∈ s, w i*|zh i| ≤ 0.81
  size : ∀ i ∈ s, |z i| ≤ 23.01
  noise : ∀ i ∈ s, |zh i-z i| ≤ b.dz
  posterior : ∀ i ∈ s, Observed b (h i) (hh i)
  trace : RowTrace b s w zh (err zh hh) G C

theorem Row.errors (r : Row b s w z zh h hh G C) (hb : Supported b) :
    |G - ∑ i ∈ s, w i*slope (z i) (err z h i)| ≤ gr b.p b.dz b.a ∧
    |C - ∑ i ∈ s, w i*(err z h i)^2| ≤ cr b.p b.dz b.a := by
  have aux (i) (hi : i ∈ s) := (r.posterior i hi).bounds hb
  have hd (i) (hi : i ∈ s) : |err zh hh i - err z h i| ≤ b.p + b.dz :=
    Arithmetic.noise (r.noise i hi) (aux i hi).2.le
  have hv (i) (hi : i ∈ s) : |err z h i| ≤ 46.02 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
    linarith only [r.size i hi,(aux i hi).1]
  have he (i) (hi : i ∈ s) : |err zh hh i| ≤ 46.05 :=
    (transport (hd i hi) (hv i hi)).trans (by linarith only [hb.small])
  exact r.trace.errors hb
    ⟨fun i hi => by linarith only [r.lower i hi],r.mass,r.moment,r.roundedMoment,
      r.noise,hd,(fun i hi => by linarith only [hv i hi]),
      (fun i hi => by linarith only [he i hi])⟩ r.lower he

end Wits.Gaussian.V14.Interpolation.Bernstein.Arithmetic

end
end

-- V14NewGramBernsteinNoise 09e405f2a8a2dddb75336b4c84fdb6b2e1b8fe1eb6e9067e2adf2ac293c76975
section
open Finset Real
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Arithmetic
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option Elab.async false
open Round
variable {b : Book} {x X m t a f z : ℝ} {k : ℤ}

def cut (m : ℝ) : ℤ := if 0 ≤ m then ⌊m⌋ else ⌈m⌉

theorem cut_error (m : ℝ) : |m-cut m| ≤ 1 := by
  unfold cut
  split
  · exact abs_le.mpr (by constructor <;> linarith only [Int.floor_le m,Int.lt_floor_add_one m])
  exact abs_le.mpr (by constructor <;> linarith only [Int.le_ceil m,Int.ceil_lt_add_one m])

theorem Supported.parameters (hb : Supported b) :
    132 ≤ (b.H:ℝ) ∧ (b.H:ℝ) ≤ 168 ∧ 1e-24 ≤ b.delta ∧ b.delta ≤ 1e-18 ∧
    b.eps ≤ 5.5e-20 ∧ b.dz ≤ 4e-18 ∧
    (50*b.eps + 0.0101*b.delta + 1e-31 ≤ b.dz) := by
  rcases hb with rfl|rfl|rfl <;> norm_num [twelve,thirteen,pin]

def Offset (b : Book) (X : ℝ) (k : ℤ) (f : ℝ) :=
  ∃ m r : ℝ, Fl (b.H*X) m ∧ cut m = k ∧ Fl ((k:ℝ)/b.H) r ∧ Fl (X-r) f

theorem Offset.error (h : Offset b X k f) (hb : Supported b)
    (hx : |x| ≤ 50) (hX : |X-x| ≤ b.delta/100) :
    |x-k/b.H| ≤ 1/(b.H:ℝ)+1e-15 ∧ |x-k/b.H| ≤ 0.008 ∧ |f| ≤ 0.008 ∧
    |f-(x-k/b.H)| ≤ 0.0101*b.delta := by
  obtain ⟨m,r,hm,rfl,hr,hf⟩ := h
  obtain ⟨hl,hu,hd,hd',_⟩ := hb.parameters
  have hp : 0 < (b.H:ℝ) := by linarith only [hl]
  have hX' : |X| ≤ 51 := (transport hX hx).trans (by linarith only [hd'])
  have hm' := hm.err (mul_bound (show |(b.H:ℝ)| ≤ 168 by rwa [abs_of_pos hp]) hX')
  have h₁ : |X-cut m/b.H| ≤ 1/(b.H:ℝ)+1e-28 := by
    rw [show X-cut m/b.H = ((b.H:ℝ)*X-cut m)/b.H by field_simp]
    rw [abs_sub_comm] at hm'
    apply div_bound (Round.chain hm' (cut_error m)) hp
    rw [add_mul,div_mul_cancel₀ _ hp.ne']
    linarith only [hl]
  have h₂ : 1/(b.H:ℝ) ≤ 0.0079 := (div_le_iff₀ hp).mpr (by linarith only [hl])
  have h₃ : |(cut m:ℝ)/b.H| ≤ 52 := by
    rw [abs_sub_comm] at h₁
    exact (transport h₁ hX').trans (by linarith only [h₂])
  have h₄ := hr.err h₃
  have h₅ : |(X-r)-(X-cut m/b.H)| ≤ 1e-34*52+1e-40 := by
    rw [sub_sub_sub_cancel_left,abs_sub_comm];exact h₄
  have h₆ : |X-r| ≤ 0.008 := (transport h₅ h₁).trans (by linarith only [h₂])
  have h₇ := hf.err h₆
  have h₈ : |(X-cut m/b.H)-(x-cut m/b.H)| ≤ b.delta/100 := by
    rw [sub_sub_sub_cancel_right];exact hX
  have h₉ := Round.chain h₇ h₅
  rw [abs_sub_comm] at hX
  have h₁₀ := Round.chain hX h₁
  exact ⟨h₁₀.trans (by linarith only [hd']), h₁₀.trans (by linarith only [h₂,hd']),
    (transport h₉ h₁).trans (by linarith only [h₂]),
    (Round.chain h₉ h₈).trans (by linarith only [hd])⟩

def NoiseTrace (b : Book) (t f z : ℝ) :=
  ∃ u v w : ℝ, Fl t u ∧ Rounded b.eps u v ∧ Rounded b.eps f w ∧ Rounded b.eps (v-w) z

theorem NoiseTrace.error (h : NoiseTrace b t f z) (hb : Supported b)
    (ht : |t| ≤ 23) (ha : |a| ≤ 0.008) (hf : |f| ≤ 0.008) (he : |f-a| ≤ 0.0101*b.delta) :
    |t-a| ≤ 23.01 ∧ |z| ≤ 23.009 ∧ |z-(t-a)| ≤ b.dz := by
  obtain ⟨u,v,w,h₁,h₂,h₃,h₄⟩ := h
  obtain ⟨_,_,_,_,hu,hd,hq⟩ := hb.parameters
  have hp := hb.check.eps_nonneg
  have h₅ := h₁.err ht
  have h₆ : |u| ≤ 24 := (transport h₅ ht).trans (by norm_num)
  have h₇ := h₂.trans (add_le_add (mul_le_mul_of_nonneg_left h₆ hp) tiny_le)
  have h₈ := h₃.trans (add_le_add (mul_le_mul_of_nonneg_left hf hp) tiny_le)
  have h₉ : |v-w| ≤ 25 := (abs_sub _ _).trans
    ((add_le_add (transport h₇ h₆) (transport h₈ hf)).trans (by linarith only [hu]))
  have hz := h₄.trans (add_le_add (mul_le_mul_of_nonneg_left h₉ hp) tiny_le)
  have h₁₀ := Round.chain h₇ h₅
  have h₁₁ := Round.chain h₈ he
  have h₁₂ := (abs_sub _ _).trans (add_le_add h₁₀ h₁₁)
  rw [show v-t-(w-a)=v-w-(t-a) by ring] at h₁₂
  have hz' := (Round.chain hz h₁₂).trans (show _ ≤ b.dz by linarith only [hp,hq])
  have ht' := (abs_sub _ _).trans (add_le_add ht ha)
  exact ⟨ht'.trans (by norm_num),(transport hz' ht').trans (by linarith only [hd]),hz'⟩

end Wits.Gaussian.V14.Interpolation.Bernstein.Arithmetic

end
end

-- V14NewGramBernsteinSource 5c4b31d415bc73f029001b2bac22252c6a518cd592767aab6d799bd49fab3392
section
open Finset Real
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Arithmetic
set_option maxHeartbeats 1700000
set_option maxRecDepth 9000
set_option Elab.async false
open Round
variable {b : Book} {x X y Y w W L l p P A a c : ℝ}

theorem Relative.divConst (h : Relative a x y) (c : ℝ) :
    Relative a (x/c) (y/c) := by
  obtain ⟨r,hr,rfl⟩ := h
  exact ⟨r,hr,by ring⟩

theorem source_density (hb : Supported b) (hx : |x| ≤ 50)
    (he : |X-x| ≤ b.delta/100) (hy : Fl (X/5) y) (hp : PhiTrace y p) :
    Relative (0.025*b.delta) (normal (x/5)) p := by
  obtain ⟨_,_,hd,hu,_⟩ := hb.parameters
  have h₁ : |x/5| ≤ 10 := div_bound hx (by norm_num) (by norm_num)
  have h₂ : |X/5| ≤ 11 := div_bound (transport he hx) (by norm_num) (by linarith only [hu])
  have h₃ : |X/5-x/5| ≤ 0.002*b.delta :=
    quot_bound he (by norm_num) (by linarith)
  have h₄ : |y-x/5| ≤ 0.0021*b.delta :=
    (Round.chain (hy.err h₂) h₃).trans (by linarith only [hd])
  have h₅ : |y| ≤ 10.01 := (transport h₄ h₁).trans (by linarith only [hu])
  have h₆ := normal_shift (h₁.trans (by norm_num : (10:ℝ)≤10.01)) h₅ h₄
    (by linarith only [hu])
  exact (h₆.compose (hp.error (h₅.trans (by norm_num)))).weaken
    (by linarith only [hd])

theorem length_factor (hb : Supported b)
    (hx : |x| ≤ 50) (hy : |y| ≤ 50) (hl : 3.48 ≤ y-x)
    (hX : |X-x| ≤ b.delta/100) (hY : |Y-y| ≤ b.delta/100)
    (hL : Fl (Y-X) L) : Relative (0.01*b.delta) (y-x) L := by
  obtain ⟨_,_,hd,hu,_⟩ := hb.parameters
  have h₁ := (abs_sub Y X).trans (add_le_add (transport hY hy) (transport hX hx))
  have h₂ : |Y-X-(y-x)| ≤ b.delta/100+b.delta/100 := by
    rw [show Y-X-(y-x) = (Y-y)-(X-x) by ring]
    exact (abs_sub _ _).trans (add_le_add hY hX)
  apply Relative.of_pct (by linarith only [hl])
  rw [abs_of_pos (show 0 < y-x by linarith only [hl])]
  exact (Round.chain (hL.err h₁) h₂).trans (by
    linarith only [hd,mul_le_mul_of_nonneg_left hl hb.check.delta])

def SourceTrace (X Y a w p : ℝ) :=
  ∃ L W u v r t : ℝ,
    Fl (Y-X) L ∧ Relative 3e-32 w W ∧
    Relative 1e-34 (W*L) u ∧ Relative 1e-34 (u/10) v ∧
    Fl (a/5) r ∧ PhiTrace r t ∧ Relative 1e-34 (v*t) p

theorem source_mass (hb : Supported b)
    (hx : |x| ≤ 50) (hy : |y| ≤ 50) (hl : 3.48 ≤ y-x) (hc : |c| ≤ 50)
    (hX : |X-x| ≤ b.delta/100) (hY : |Y-y| ≤ b.delta/100)
    (ha : |a-c| ≤ b.delta/100)
    (h : SourceTrace X Y a w p) :
    Relative (0.04*b.delta) (w*(y-x)/10 * normal (c/5)) p := by
  obtain ⟨L,W,u,v,r,t,hL,hW,hu,hv,hr,ht,hp⟩ := h
  have h₁ := length_factor hb hx hy hl hX hY hL
  have h₂ := source_density hb hc ha hr ht
  have h₃ := (((hW.mul h₁).compose hu).divConst 10).compose hv
  exact ((h₃.mul h₂).compose hp).weaken (by linarith only [hb.parameters.2.2.1])

theorem cut_mass (hb : Supported b)
    (hx : |x| ≤ 50) (he : |X-x| ≤ b.delta/100)
    (hy : Fl (X/5) y) (hp : PhiTrace y p) (hP : Relative 1e-34 (p/5) P) :
    Relative (0.04*b.delta) (normal (x/5)/5) P :=
  (((source_density hb hx he hy hp).divConst 5).compose hP).weaken
    (by linarith only [hb.parameters.2.2.1])

theorem Relative.as_weight (hb : Supported b) (hx : 0 ≤ x)
    (h : Relative (0.04*b.delta) x y) : |y-x| ≤ b.delta*x := by
  have hd := hb.parameters.2.2.2.1
  have hu : 0.04*b.delta < 1 := by linarith only [hd]
  have he := h.accuracy hu
  rw [abs_of_nonneg hx] at he
  refine he.trans (mul_le_mul_of_nonneg_right ?_ hx)
  rw [loss,div_le_iff₀ (by linarith only [hu])]
  linarith only [hb.check.delta,mul_le_mul_of_nonneg_left hd hb.check.delta]

end Wits.Gaussian.V14.Interpolation.Bernstein.Arithmetic

end
end

-- V14NewGramBernsteinScaled 5da78807d5719a30d6726eaccb8c5423c8cba89cdb13032ae3eff15b2aaf9854
section
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Arithmetic
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000
set_option Elab.async false
open Round

variable {k n : ℕ} {d D x X y : ℝ}

theorem scale_ratio (hd : 1 ≤ d) (hD : Fl d D) : 0 < D ∧ |d/D-1| ≤ 3e-34 := by
  have h₁ := hD.err (abs_of_nonneg (show 0 ≤ d by linarith)).le
  have h₂ : 0.99*d ≤ D := by linarith only [(abs_le.mp h₁).1,hd]
  have h₃ : 0 < D := by linarith only [h₂,hd]
  refine ⟨h₃,?_⟩
  rw [show d/D-1=(d-D)/D by field_simp]
  rw [abs_sub_comm] at h₁
  exact div_bound h₁ h₃ (by linarith only [h₂,hd])

/-- Signed input parser, followed by the independently rounded decimal
    scale and its binary128 division. -/
def Scaled (d x y : ℝ) :=
  ∃ (k n : ℕ) (s a D : ℝ), k ≤ 82 ∧ Parse k n a ∧ (s=1 ∨ s= -1) ∧
    x = s*n/d ∧ Fl d D ∧ Relative 1e-34 (s*a/D) y

theorem Scaled.factor (h : Scaled d x y) (hd : 1 ≤ d) :
    Relative 3e-32 x y := by
  obtain ⟨k,n,s,a,D,hk,hp,_,rfl,hD,hy⟩ := h
  obtain ⟨h₁,h₂⟩ := scale_ratio hd hD
  have h₃ := ((Relative.base s).mul (hp.relative hk)).divConst d
  have h₄ := Relative.single h₂ (s*a/d)
  rw [show s*a/d*(d/D)=s*a/D by field_simp [show d ≠ 0 by linarith only [hd]]] at h₄
  exact ((h₃.compose h₄).compose hy).weaken (by norm_num)

theorem Scaled.accuracy (h : Scaled d x y) (hd : 1 ≤ d) :
    |y-x| ≤ 3.1e-32 * |x| :=
  ((h.factor hd).accuracy (by norm_num)).trans
    (mul_le_mul_of_nonneg_right (by norm_num [loss]) (abs_nonneg _))

end Wits.Gaussian.V14.Interpolation.Bernstein.Arithmetic

end
end

-- V14NewGramBernsteinSecond 0c38be3662fdb9ab3d7ced1e81f58383ed2138feec46a5ac44139ce00a85475a
section
open Finset Real
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Recurrence
set_option maxRecDepth 15000
set_option maxHeartbeats 2700000
set_option Elab.async false
variable {x y R E L : ℝ} {n k : ℕ}

/-- The allowable real arguments of the Chebyshev recurrence.
    This form never divides by the Bernstein parameter. -/
structure Region (R x : ℝ) : Prop where
  low : 1 ≤ R
  high : 2*|x| * R ≤ R^2+1

theorem Region.positive (h : Region R x) : 0 < R := lt_of_lt_of_le zero_lt_one h.low

theorem Region.upper (h : Region R x) : |x| ≤ R := by
  have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) h.low 2
  apply le_of_mul_le_mul_right _ h.positive
  linarith only [hs,h.high]

theorem cheb_step (n : ℕ) (x : ℝ) : cheb (n+2) x = 2*x*cheb (n+1) x - cheb n x := by rw [cheb]

theorem parity (x : ℝ) (n : ℕ) : cheb n (-x) = (-1)^n*cheb n x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [cheb]
  | one => simp [cheb]
  | more n h₀ h₁ =>
    rw [cheb_step,cheb_step n x,h₀,h₁,pow_succ (-1:ℝ) (n+1),pow_succ (-1:ℝ) n]
    ring

theorem growth (h : Region R x) (hx : 1 ≤ x) (n : ℕ) :
    0 ≤ cheb n x ∧ cheb n x ≤ cheb (n+1) x ∧ cheb (n+1) x ≤ R*cheb n x := by
  have hp : 0 ≤ x := le_trans zero_le_one hx
  have hb := h.high
  rw [abs_of_nonneg hp] at hb
  induction n with
  | zero =>
    have hs := h.upper
    rw [abs_of_nonneg hp] at hs
    simpa [cheb] using And.intro hx hs
  | succ n ih =>
    obtain ⟨h₀,h₁,h₂⟩ := ih
    have hn := h₀.trans h₁
    refine ⟨hn,?_,?_⟩
    · rw [cheb_step n]
      linarith only [mul_le_mul_of_nonneg_right hx hn,h₁]
    rw [cheb_step n]
    apply le_of_mul_le_mul_right _ h.positive
    linarith only [mul_le_mul_of_nonneg_right hb hn,h₂]

theorem Region.first (h : Region R x) (n : ℕ) : |cheb n x| ≤ R^n := by
  rcases le_or_gt |x| 1 with hx|hx
  · rw [←Real.cos_arccos (abs_le.mp hx).1 (abs_le.mp hx).2,cheb_at]
    exact (Real.abs_cos_le_one _).trans (one_le_pow₀ h.low)
  have h₁ : Region R |x| := ⟨h.low,by rw [abs_abs];exact h.high⟩
  have h₂ (n : ℕ) : cheb n |x| ≤ R^n := by
    induction n with
    | zero => simp [cheb]
    | succ n ih =>
      rw [pow_succ']
      exact (growth h₁ hx.le n).2.2.trans (mul_le_mul_of_nonneg_left ih h.positive.le)
  have h₃ : |cheb n (|x|)| ≤ R^n := by rw [abs_of_nonneg (growth h₁ hx.le n).1];exact h₂ n
  rcases le_total 0 x with he|he
  · rwa [abs_of_nonneg he] at h₃
  rw [abs_of_nonpos he,parity,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] at h₃
  exact h₃

def second : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => 2*x
  | n+2, x => 2*x*second (n+1) x - second n x

theorem second_step (n : ℕ) (x : ℝ) : second (n+2) x = 2*x*second (n+1) x - second n x := by rw [second]

theorem relation (x : ℝ) (n : ℕ) :
    second (n+2) x = 2*cheb (n+2) x + second n x := by
  induction n using Nat.twoStepInduction with
  | zero => simp only [second,cheb];ring
  | one => simp only [second,cheb];ring
  | more n h₀ h₁ =>
    rw [second_step (n+2),cheb_step (n+2),h₁,show n+1+2=n+2+1 by omega]
    linarith only [second_step n x,h₀]

theorem Region.second_bound (h : Region R x) (n : ℕ) :
    |second n x| ≤ (n+1:ℝ)*R^n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [second]
  | one =>
    rw [second,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    norm_num
    linarith only [h.upper]
  | more n h₀ _ =>
    rw [relation]
    refine (abs_add_le _ _).trans ((add_le_add (Round.mul_bound
      (le_refl |(2:ℝ)|) (h.first _)) h₀).trans ?_)
    rw [abs_of_pos (by norm_num : (0:ℝ)<2)]
    push_cast
    have h₁ : R^n ≤ R^(n+2) := pow_le_pow_right₀ h.low (by omega)
    linarith only [mul_le_mul_of_nonneg_left h₁ (by positivity : (0:ℝ) ≤ n+1)]

theorem certified (hx : |x| ≤ 1.0500000001) : Region 1.38 x :=
  ⟨by norm_num,by linarith only [hx]⟩

theorem rounded_unit (hx : |x| ≤ 1+1e-25) : Region (1+1e-12) x :=
  ⟨by norm_num,by linarith only [hx]⟩

end Wits.Gaussian.V14.Interpolation.Bernstein.Recurrence

end
end

-- V14NewGramBernsteinConvolution 6f7be86cdbe36075067940a8134a7297acd0d84662bc06512d1bc38c5e640448
section
open Finset Real
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Recurrence
set_option maxRecDepth 15000
set_option maxHeartbeats 2700000
set_option Elab.async false
variable {x y R E L : ℝ} {n k : ℕ}

variable {v f : ℕ → ℝ}

/-- Response of the inhomogeneous three-term recurrence to the driving
    sequence. The zeroth input fixes the value at the first step. -/
def green (x : ℝ) (f : ℕ → ℝ) (k : ℕ) := ∑ j ∈ range k, second (k-1-j) x * f j

theorem green_recur (x : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    green x f (n+2) = 2*x*green x f (n+1) - green x f n + f (n+1) := by
  unfold green
  rw [sum_range_succ (n:=n+1),sum_range_succ (n:=n),sum_range_succ (n:=n)
    (f:=fun i => second (n+1-1-i) x * f i)]
  have he : ∑ i ∈ range n, second (n+2-1-i) x * f i =
      2*x*(∑ i ∈ range n, second (n+1-1-i) x * f i) -
      ∑ i ∈ range n, second (n-1-i) x * f i := by
    rw [mul_sum,←sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [show n+2-1-i = n-1-i+2 by omega,show n+1-1-i = n-1-i+1 by omega,second_step (n-1-i)]
    ring
  rw [he,show n+2-1-n = 1 by omega,show n+2-1-(n+1) = 0 by omega,
    show n+1-1-n = 0 by omega,show second 1 x = 2*x by rfl,show second 0 x = 1 by rfl]
  ring

def drive (x : ℝ) (v : ℕ → ℝ) : ℕ → ℝ
  | 0 => v 1
  | j+1 => v (j+2) - (2*x*v (j+1)-v j)

theorem green_eq (x : ℝ) (h : v 0 = 0) (n : ℕ) : green x (drive x v) n = v n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [green,h]
  | one => simp [green,drive,second]
  | more n h₀ h₁ =>
    rw [green_recur,h₀,h₁,drive]
    ring

theorem triangular (n : ℕ) :
    (∑ j ∈ range n, ((n:ℝ)-j)) = n*(n+1:ℝ)/2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ]
    push_cast
    simp_rw [show ∀ j : ℕ, (n:ℝ)+1-j = ((n:ℝ)-j)+1 by intros;ring]
    rw [sum_add_distrib,ih,sum_const,card_range,nsmul_eq_mul]
    ring

theorem green_bound (h : Region R x) (hf : |f 0| ≤ E) {C : ℝ}
    (hc : ∀ j < n, R^(n-1-j)*|f (j+1)| ≤ C) :
    |green x f (n+1)| ≤ ((n:ℝ)+1)*R^n*E + n*(n+1:ℝ)/2*C := by
  rw [green,sum_range_succ',Nat.add_sub_cancel,Nat.sub_zero]
  refine (abs_add_le _ _).trans ?_
  rw [add_comm (((n:ℝ)+1)*R^n*E)]
  refine add_le_add ?_ (Round.mul_bound (h.second_bound n) hf)
  rw [←triangular,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro j hj
  have hh := mem_range.mp hj
  rw [show n-(j+1) = n-1-j by omega]
  refine (Round.mul_bound (h.second_bound _) (le_refl |f (j+1)|)).trans ?_
  rw [mul_assoc,show ((n-1-j:ℕ):ℝ)+1 = n-j by
    rw [←Nat.cast_one (R:=ℝ),←Nat.cast_add,←Nat.cast_sub (by omega : j ≤ n)]
    congr 1;omega]
  exact mul_le_mul_of_nonneg_left (hc j hh) (sub_nonneg.mpr (by exact_mod_cast hh.le))

end Wits.Gaussian.V14.Interpolation.Bernstein.Recurrence


end
end

-- V14NewGramBernsteinPropagation 811d1e33440b0cb3ee36f0dba69df82e56577d802876564d266329a451725187
section
open Finset Real
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Recurrence
set_option maxRecDepth 15000
set_option maxHeartbeats 2700000
set_option Elab.async false
variable {x y R E L : ℝ} {n k : ℕ}

variable {v p : ℕ → ℝ}

/-- Separate the error of the input from the local errors of later
    steps. The second-kind bound is used at the remaining degree. -/
theorem driven (h : Region R y) (hv : v 0 = 0) (h₁ : |v 1| ≤ E)
    (hl : 0 ≤ L) (hf : ∀ j < n, |drive y v (j+1)| ≤ 2*E*R^(j+1)+L) :
    |v (n+1)| ≤ (((n:ℝ)+1)^2 * E + n*(n+1:ℝ)/2 * L)*R^n := by
  have hr := h.positive
  have hc (j : ℕ) (hj : j < n) :
      R^(n-1-j)*|drive y v (j+1)| ≤ (2*E+L)*R^n := by
    refine (mul_le_mul_of_nonneg_left (hf j hj) (by positivity : 0 ≤ R^(n-1-j))).trans ?_
    rw [mul_add,mul_left_comm,←pow_add,show n-1-j+(j+1)=n by omega,add_mul]
    apply add_le_add le_rfl
    rw [mul_comm L]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.low (by omega)) hl
  rw [←green_eq y hv (n+1)]
  exact (green_bound (f:=drive y v) h h₁ hc).trans_eq (by ring)

theorem propagated (hx : Region R x) (hy : Region R y) (he : |y-x| ≤ E)
    (hl : 0 ≤ L) (hp : p 0 = 1) (hp' : p 1 = y)
    (hf : ∀ j < n, |p (j+2)-(2*y*p (j+1)-p j)| ≤ L) :
    |p (n+1) - cheb (n+1) x| ≤ (((n:ℝ)+1)^2 * E + n*(n+1:ℝ)/2 * L)*R^n := by
  let v := fun j => p j - cheb j x
  have hv : v 0 = 0 := by simp [v,hp,cheb]
  have h₁ : |v 1| ≤ E := by simpa only [v,hp',cheb] using he
  refine driven hy hv h₁ hl ?_
  intro j hj
  have hh : drive y v (j+1) = 2*(y-x)*cheb (j+1) x + (p (j+2)-(2*y*p (j+1)-p j)) := by
    rw [drive]
    unfold v
    rw [cheb_step j]
    ring
  rw [hh]
  exact (abs_add_le _ _).trans (add_le_add (Round.mul_bound (Round.mul_bound
    (by norm_num : |(2:ℝ)| ≤ 2) he) (hx.first _)) (hf j hj))

theorem input_error (hx : Region R x) (hy : Region R y) (n : ℕ) :
    |cheb n y-cheb n x| ≤ n^2 * R^(n-1) * |y-x| := by
  cases n with
  | zero => simp [cheb]
  | succ n =>
    have hh := propagated (p:=fun j => cheb j y) (n:=n) hx hy (le_refl |y-x|)
      (le_refl (0:ℝ)) rfl rfl (fun j _ => by simp only [cheb_step j,sub_self,abs_zero,le_refl])
    rw [Nat.add_sub_cancel]
    push_cast
    exact hh.trans_eq (by ring)

end Wits.Gaussian.V14.Interpolation.Bernstein.Recurrence

end
end

-- V14NewGramBernsteinLedger 701f838ffb46547648f065474e945769bf57aed5b48b00e133a2882ad457805d
section
open Finset Real
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Tables
set_option maxRecDepth 21000
set_option maxHeartbeats 3100000
set_option Elab.async false
open Round Arithmetic
variable {k n : ℕ} {a : ℤ} {l : List ℤ} {s t y A E M : ℝ} {p F : ℕ → ℝ}


def mass (l : List ℤ) := (column l:ℝ)/(Outer.scale:ℝ)
def weight (p : Outer.Polynomial) := (budget p:ℝ)/(Outer.scale:ℝ)

def degree (n k : ℕ) (l : List ℤ) :=
  (l.drop (n+1-k)).all (fun v => v == 0) = true

def clean (n : ℕ) (l : List ℤ) := l.length = 21 ∧ degree n 0 l ∧ mass l < 50

theorem mass_pos (l : List ℤ) : 0 ≤ mass l := by unfold mass; positivity

theorem mass_cons (a : ℤ) (l : List ℤ) :
    mass (a::l) = |Outer.ordinate a| + mass l := by
  rw [mass,column,Nat.cast_add,add_div,mass,Outer.ordinate,abs_div,
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) Outer.scale),Nat.cast_natAbs,Int.cast_abs]

theorem weight_cons (l : List ℤ) (p : Outer.Polynomial) :
    weight (l::p) = mass l + 2*weight p := by
  rw [weight,budget,weight,mass]
  push_cast
  ring

theorem inspect_clean (h : inspect n l = true) : clean n l := by
  simp only [inspect,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  refine ⟨h.1.1,h.1.2,?_⟩
  rw [mass,div_lt_iff₀ (by norm_num [Outer.scale] : (0:ℝ) < Outer.scale)]
  exact_mod_cast h.2

theorem cell_clean {p : Outer.Polynomial} (h : profile n p = true) :
    p.length = 11 ∧ (∀ l ∈ p, clean n l) ∧ weight p < 50 := by
  simp only [profile,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  refine ⟨h.1.1,fun l hl => inspect_clean (List.all_eq_true.mp h.1.2 l hl),?_⟩
  rw [weight,div_lt_iff₀ (by norm_num [Outer.scale] : (0:ℝ) < Outer.scale)]
  exact_mod_cast h.2

theorem certified {m : ℕ} {c : Fin (m+1) → List ℤ} {v : Fin m → Outer.Polynomial}
    (h : checked n c v = true) :
    (∀ i, clean n (c i)) ∧
      ∀ i, (v i).length = 11 ∧ (∀ l ∈ v i, clean n l) ∧ weight (v i) < 50 := by
  rw [checked,Bool.and_eq_true] at h
  obtain ⟨h₀,h₁⟩ := h
  exact ⟨fun i => inspect_clean (List.all_eq_true.mp h₀ i (List.mem_finRange i)),
    fun i => cell_clean (List.all_eq_true.mp h₁ i (List.mem_finRange i))⟩

theorem degree.tail (h : degree n k (a::l)) :
    (k ≤ n ∨ a = 0) ∧ degree n (k+1) l := by
  unfold degree at *
  rcases le_or_gt k n with hk|hk
  · rw [show n+1-k = (n+1-(k+1))+1 by omega,List.drop_succ_cons] at h
    exact ⟨Or.inl hk,h⟩
  rw [show n+1-k = 0 by omega,List.drop_zero,List.all_cons,Bool.and_eq_true,
    beq_iff_eq] at h
  rw [show n+1-(k+1) = 0 by omega,List.drop_zero]
  exact ⟨Or.inr h.1,h.2⟩

def exactDot (F : ℕ → ℝ) (k : ℕ) : List ℤ → ℝ
  | [] => 0
  | a::l => F k * Outer.ordinate a + exactDot F (k+1) l

theorem same_cheb (k : ℕ) (x : ℝ) : Outer.cheb k x = cheb k x := by
  induction k using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more k h₀ h₁ => rw [Outer.recur,Recurrence.cheb_step,h₀,h₁]

theorem real_dot (x : ℝ) (k : ℕ) (l : List ℤ) :
    exactDot (fun j => cheb j x) k l = Outer.evaluate x Outer.ordinate k l := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => rw [exactDot,Outer.evaluate,ih,same_cheb]

theorem exact_bound (h : degree n k l)
    (hF : ∀ j ≤ n, |F j| ≤ M) : |exactDot F k l| ≤ M*mass l := by
  induction l generalizing k with
  | nil => simp [exactDot,mass,column]
  | cons a l ih =>
    rw [exactDot,mass_cons,mul_add]
    refine binary_sum ?_ (ih h.tail.2)
    rcases h.tail.1 with hk|ha
    · exact mul_bound (hF k hk) le_rfl
    simp [ha,Outer.ordinate]

end Wits.Gaussian.V14.Interpolation.Bernstein.Tables

end
end

-- V14NewGramBernsteinColumnRound 5135fa9d1a76361a8782d220be13148a399f4d81aebc3f7d98a199e14adf9de5
section
open Finset Real
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Tables
set_option maxRecDepth 21000
set_option maxHeartbeats 3100000
set_option Elab.async false
open Round Arithmetic
variable {k n : ℕ} {a : ℤ} {l : List ℤ} {s t y A E M : ℝ} {p F : ℕ → ℝ}

variable {u r v B : ℝ}

/-- A loop over the 21 phase coefficients. The zero high coefficients
    are still read, multiplied, and added. -/
def DotTrace (p : ℕ → ℝ) (t : ℝ) (k : ℕ) (s : ℝ) : List ℤ → Prop
  | [] => t = s
  | a::l => ∃ A u v, Scaled Outer.scale (Outer.ordinate a) A ∧
      Fl (p k*A) u ∧ Fl (s+u) v ∧ DotTrace p t (k+1) v l

theorem column_product (ha : Scaled Outer.scale (Outer.ordinate a) A) (hu : Fl (p k*A) u)
    (h : k ≤ n ∨ a = 0) (hm : 1 ≤ M) (_he : 0 ≤ E)
    (hp : ∀ j ≤ n, |p j-F j| ≤ E ∧ |p j| ≤ M) :
    |u| ≤ 1.01*M*|Outer.ordinate a| + 1e-40 ∧
    |u-F k*Outer.ordinate a| ≤ (E+4e-32*M)*|Outer.ordinate a| + 1e-40 := by
  have h₁ := ha.accuracy (by norm_num [Outer.scale])
  rcases h with hk|h₀
  · obtain ⟨h₂,h₃⟩ := hp k hk
    have h₄ := mul_bound h₃ (transport h₁ (le_refl |Outer.ordinate a|))
    have h₅ := hu.err h₄
    have h₆ := Round.chain h₅ (Round.chain (bound_times h₃ h₁)
      (times_bound h₂ (le_refl |Outer.ordinate a|)))
    have h₇ := mul_nonneg (show 0 ≤ M by linarith only [hm]) (abs_nonneg (Outer.ordinate a))
    constructor
    · linarith only [transport h₅ h₄,h₇]
    linarith only [h₆,h₇]
  have hz : Outer.ordinate a = 0 := by simp [h₀,Outer.ordinate]
  rw [hz] at h₁ ⊢
  have hz' : A = 0 := by simpa only [sub_zero,abs_zero,mul_zero,abs_nonpos_iff] using h₁
  rw [hz',mul_zero] at hu
  have hb := hu.err (by norm_num : |(0:ℝ)| ≤ 0)
  rw [sub_zero,mul_zero,zero_add] at hb
  simp only [abs_zero,mul_zero,zero_add,sub_zero]
  exact ⟨hb,hb⟩

theorem column_add (ha : Scaled Outer.scale (Outer.ordinate a) A) (hu : Fl (p k*A) u)
    (hv : Fl (s+u) v) (h : k ≤ n ∨ a = 0) (hm : 1 ≤ M) (he : 0 ≤ E)
    (hp : ∀ j ≤ n, |p j-F j| ≤ E ∧ |p j| ≤ M) :
    |v| ≤ (1+2e-34)*|s| + 1.02*M*|Outer.ordinate a| + 3e-40 ∧
    |v-(s+F k*Outer.ordinate a)| ≤ 1e-34*|s| + (E+5e-32*M)*|Outer.ordinate a| + 3e-40 := by
  obtain ⟨hs,ht⟩ := column_product ha hu h hm he hp
  have hh := binary_sum (le_refl |s|) hs
  have hf := hv.err hh
  have h₁ : |s+u-(s+F k*Outer.ordinate a)| ≤ (E+4e-32*M)*|Outer.ordinate a| + 1e-40 := by
    rw [add_sub_add_left_eq_sub]
    exact ht
  have hw := mul_nonneg (show 0 ≤ M by linarith only [hm]) (abs_nonneg (Outer.ordinate a))
  constructor
  · linarith only [transport hf hh,hw,abs_nonneg s]
  linarith only [Round.chain hf h₁,hw]

theorem DotTrace.cost (h : DotTrace p t k s l) (hd : degree n k l)
    (hm : 1 ≤ M) (he : 0 ≤ E) (hl : l.length ≤ 21)
    (hp : ∀ j ≤ n, |p j-F j| ≤ E ∧ |p j| ≤ M) :
    |t-(s+exactDot F k l)| ≤
      l.length*(2e-34*|s| + 4e-40) + (E+6e-32*M)*mass l := by
  induction l generalizing k s with
  | nil =>
    change t = s at h
    simp [h,exactDot,mass,column]
  | cons a l ih =>
    rw [DotTrace] at h
    obtain ⟨A,u,v,hA,hu,hv,h⟩ := h
    have hlen : l.length ≤ 20 := by (have h_ := hl; simp [] at h_ ⊢; linarith)
    have hn : (l.length:ℝ) ≤ 20 := by exact_mod_cast hlen
    obtain ⟨h₁,h₂⟩ := column_add hA hu hv hd.tail.1 hm he hp
    have h₃ := ih h hd.tail.2 (hlen.trans (by decide))
    have h₄ := Round.chain h₃
      (show |v+exactDot F (k+1) l-((s+F k*Outer.ordinate a)+exactDot F (k+1) l)| ≤
        1e-34*|s| + (E+5e-32*M)*|Outer.ordinate a| + 3e-40 by
          rw [add_sub_add_right_eq_sub];exact h₂)
    rw [exactDot,←add_assoc,mass_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    have hw := mul_nonneg (show 0 ≤ M by linarith only [hm]) (abs_nonneg (Outer.ordinate a))
    have h₅ := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) l.length)
    linarith only [h₄,h₅,hn,hw,abs_nonneg s,mul_le_mul_of_nonneg_right hn hw,
      mul_le_mul_of_nonneg_right hn (abs_nonneg s)]

theorem DotTrace.error (h : DotTrace p t 0 0 l) (hd : clean n l)
    (hm : 1 ≤ M) (he : 0 ≤ E)
    (hp : ∀ j ≤ n, |p j-F j| ≤ E ∧ |p j| ≤ M) :
    |t-exactDot F 0 l| ≤ (E+6e-32*M)*mass l + 1e-38 := by
  have hh := h.cost hd.2.1 hm he hd.1.le hp
  rw [zero_add,abs_zero,hd.1] at hh
  norm_num at hh
  linarith only [hh]

end Wits.Gaussian.V14.Interpolation.Bernstein.Tables

end
end

-- V14NewGramBernsteinSeriesTotal fea2b2070de053bd6c881cbcbf6569ccb386144fa8deabfab795cdb542deff8c
section
open Finset Real
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Tables
set_option maxRecDepth 21000
set_option maxHeartbeats 3100000
set_option Elab.async false
open Round Arithmetic
variable {k n : ℕ} {l : List ℤ} {p : Outer.Polynomial}
    {s t u v A B E D M : ℝ} {F : ℕ → List ℤ → ℝ} {T : ℕ → List ℤ → ℝ → Prop}


def total (F : ℕ → List ℤ → ℝ) (k : ℕ) : Outer.Polynomial → ℝ
  | [] => 0
  | l::p => F k l + total F (k+1) p

def Accumulate (T : ℕ → List ℤ → ℝ → Prop) (t : ℝ) (k : ℕ) (s : ℝ) :
    Outer.Polynomial → Prop
  | [] => t = s
  | l::p => ∃ u v, T k l u ∧ Fl (s+u) v ∧ Accumulate T t (k+1) v p

def Estimates (T : ℕ → List ℤ → ℝ → Prop) (F : ℕ → List ℤ → ℝ)
    (n : ℕ) (B E D : ℝ) :=
  ∀ k ≤ 10, ∀ l, clean n l → 2^k*mass l ≤ 50 → ∀ u, T k l u →
    |u| ≤ B ∧ |u-F k l| ≤ E*(2^k*mass l) + D

theorem weight_pos (p : Outer.Polynomial) : 0 ≤ weight p := by
  unfold weight
  positivity

theorem split_weight (k : ℕ) (l : List ℤ) (p : Outer.Polynomial) :
    2^k*weight (l::p) = 2^k*mass l + 2^(k+1)*weight p := by
  rw [weight_cons,pow_succ];ring

theorem item_pos (k : ℕ) (l : List ℤ) : 0 ≤ 2^k*mass l :=
  mul_nonneg (by positivity) (mass_pos _)

theorem update_acc (h : Fl (s+u) v) (hk : k ≤ 10) (hB : 1 ≤ B)
    (hs : |s| ≤ (k+1:ℝ)*(2*B)) (hu : |u| ≤ B) :
    |v| ≤ ((k+1:ℕ)+1:ℝ)*(2*B) ∧ |v-(s+u)| ≤ 3e-33*B := by
  have h₁ := binary_sum hs hu
  have h₂ := h.err h₁
  have h₃ : (k:ℝ)*B ≤ 10*B :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by linarith only [hB])
  rw [Nat.cast_add,Nat.cast_one]
  constructor
  · linarith only [transport h₂ h₁,h₃,hB]
  linarith only [h₂,h₃,hB]

theorem Accumulate.error (ht : Accumulate T t k s p) (hk : p.length+k ≤ 11)
    (he : Estimates T F n B E D) (hB : 1 ≤ B) (hs : |s| ≤ (k+1:ℝ)*(2*B))
    (hp : ∀ l ∈ p, clean n l) (hw : 2^k*weight p ≤ 50) :
    |t-(s+total F k p)| ≤ E*(2^k*weight p) + p.length*(D+3e-33*B) := by
  induction p generalizing k s with
  | nil =>
    change t = s at ht
    simp [ht,total,weight,budget]
  | cons l p ih =>
    rw [List.length_cons] at hk
    rw [split_weight] at hw ⊢
    rw [Accumulate] at ht
    obtain ⟨u,v,hu,hv,h⟩ := ht
    have h₀ : k ≤ 10 := by omega
    have h₁ : 0 ≤ 2^(k+1)*weight p := mul_nonneg (by positivity) (weight_pos p)
    obtain ⟨h₂,h₃⟩ := he k h₀ l (hp _ (by simp))
      (by linarith only [h₁,hw]) u hu
    obtain ⟨h₄,h₅⟩ := update_acc hv h₀ hB hs h₂
    have h₆ := ih h (by omega) h₄ (fun a ha => hp a (List.mem_cons_of_mem _ ha))
      (by linarith only [item_pos k l,hw])
    have h₇ := Round.chain h₅
      (show |s+u-(s+F k l)| ≤ E*(2^k*mass l)+D by rw [add_sub_add_left_eq_sub];exact h₃)
    have h₈ := Round.chain h₆
      (show |v+total F (k+1) p-((s+F k l)+total F (k+1) p)| ≤
        3e-33*B+(E*(2^k*mass l)+D) by rw [add_sub_add_right_eq_sub];exact h₇)
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,total,←add_assoc]
    linarith only [h₈]

theorem Accumulate.cell (ht : Accumulate T t 0 s p) (hf : profile n p = true)
    (he : Estimates T F n B E D) (hB : 1 ≤ B) (hE : 0 ≤ E) (hs : |s| ≤ 2*B) :
    |t-(s+total F 0 p)| ≤ E*50 + 11*(D+3e-33*B) := by
  obtain ⟨hl,hp,hw⟩ := cell_clean hf
  have hh := ht.error (by omega) he hB (by simpa using hs) hp (by simpa using hw.le)
  rw [hl,pow_zero,one_mul,Nat.cast_ofNat] at hh
  exact hh.trans (add_le_add_left (mul_le_mul_of_nonneg_left hw.le hE) _)

end Wits.Gaussian.V14.Interpolation.Bernstein.Tables

end
end

-- V14NewGramBernsteinSeriesReading 2705fbcf6c6eedb3f76818a90c4c256732ed0ff56f608315205b0342c8682b14
section
open Finset Real
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Tables
set_option maxRecDepth 21000
set_option maxHeartbeats 3100000
set_option Elab.async false
open Round Arithmetic
variable {k n : ℕ} {l : List ℤ} {p : Outer.Polynomial}
    {s t u v A B E D M : ℝ} {P F Q R : ℕ → ℝ} {δ X y x : ℝ}


def Readings (n : ℕ) (P F : ℕ → ℝ) (E M : ℝ) :=
  ∀ j ≤ n, |P j-F j| ≤ E ∧ |P j| ≤ M

theorem Readings.relax {E' M' : ℝ} (h : Readings n P F E M) (hE : E ≤ E') (hM : M ≤ M') :
    Readings n P F E' M' :=
  fun j hj => ⟨(h j hj).1.trans hE,(h j hj).2.trans hM⟩

theorem Readings.estimates (h : Readings n P F E M)
    (hv : DotTrace P v 0 0 l) (hl : clean n l)
    (hm : 1 ≤ M) (he : 0 ≤ E) :
    |v-exactDot F 0 l| ≤ (E+6e-32*M)*mass l+1e-38 ∧
    |exactDot F 0 l| ≤ (E+M)*mass l := by
  refine ⟨hv.error hl hm he h, exact_bound hl.2.1 ?_⟩
  intro j hj
  obtain ⟨h₁,h₂⟩ := h j hj
  rw [abs_sub_comm] at h₁
  exact transport h₁ h₂

theorem weighted_product (hu : Fl (s*v) u) (hk : k ≤ 10)
    (hv : |v-x| ≤ E*mass l+1e-38) (hx : |x| ≤ M*mass l)
    (hs : |s| ≤ A*2^k) (ht : |s-t| ≤ δ)
    (hA : 1 ≤ A) (hm : 0 ≤ M) (he : 0 ≤ E) :
    |u| ≤ 1.01*A*(E+M)*(2^k*mass l)+A*2e-35 ∧
    |u-t*x| ≤ (A*E+δ*M+1e-34*A*(E+M))*(2^k*mass l)+A*2e-35 := by
  have hA₀ : 0 ≤ A := by linarith only [hA]
  have hp : (2:ℝ)^k ≤ 1024 :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk).trans (by norm_num)
  have h₁ : |s*v| ≤ A*(E+M)*(2^k*mass l)+A*1.1e-35 := by
    have hh := mul_bound hs (transport hv hx)
    linarith only [hh,mul_le_mul_of_nonneg_left hp hA₀,hA₀]
  have h₂ : |s*v-s*x| ≤ A*E*(2^k*mass l)+A*1.1e-35 := by
    have hh := bound_times hs hv
    linarith only [hh,mul_le_mul_of_nonneg_left hp hA₀,hA₀]
  have hw : mass l ≤ 2^k*mass l := le_mul_of_one_le_left (mass_pos _)
    (one_le_pow₀ (by norm_num))
  have h₃ := times_bound ht (hx.trans (mul_le_mul_of_nonneg_left hw hm))
  have h₄ := hu.err h₁
  have h₅ := mul_nonneg (mul_nonneg hA₀ (add_nonneg he hm)) (item_pos k l)
  constructor
  · linarith only [transport h₄ h₁,h₅,hA]
  linarith only [Round.chain h₄ (Round.chain h₂ h₃),hA]

def ProductTrace (P Q : ℕ → ℝ) (k : ℕ) (l : List ℤ) (u : ℝ) :=
  ∃ v, DotTrace P v 0 0 l ∧ Fl (Q k*v) u

def productValue (F R : ℕ → ℝ) (k : ℕ) (l : List ℤ) := R k*exactDot F 0 l

theorem product_estimate (h : Readings n P F E M)
    (hq : ∀ j ≤ 10, |Q j| ≤ A*2^j ∧ |Q j-R j| ≤ δ)
    (hm : 1 ≤ M) (he : 0 ≤ E) (ha : 1 ≤ A)
    (hB : 1.01*A*((E+6e-32*M)+(E+M))*50+A*2e-35 ≤ B)
    (hD : A*(E+6e-32*M)+δ*(E+M)+1e-34*A*((E+6e-32*M)+(E+M)) ≤ D) :
    Estimates (ProductTrace P Q) (productValue F R) n B D (A*2e-35) := by
  intro k hk l hl hw u hu
  obtain ⟨v,hv,hh⟩ := hu
  obtain ⟨h₁,h₂⟩ := h.estimates hv hl hm he
  have hm₀ : 0 ≤ M := by linarith only [hm]
  have ha₀ : 0 ≤ A := by linarith only [ha]
  obtain ⟨h₃,h₄⟩ := weighted_product hh hk h₁ h₂ (hq k hk).1 (hq k hk).2 ha
    (by positivity) (by positivity)
  refine ⟨h₃.trans ((add_le_add_left (mul_le_mul_of_nonneg_left hw (by positivity)) _).trans hB),?_⟩
  exact h₄.trans (add_le_add_left (mul_le_mul_of_nonneg_right hD (item_pos _ _)) _)

end Wits.Gaussian.V14.Interpolation.Bernstein.Tables

end
end

-- V14NewGramBernsteinSteps a7443f4598fcb4a01d65e53b872ecb1e6d9b01316924911f8fcd31fdcf91b82e
section
open Finset Real
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Recurrence
set_option maxRecDepth 15000
set_option maxHeartbeats 2700000
set_option Elab.async false
variable {x y R E L : ℝ} {n k : ℕ}

open Round
variable {p : ℕ → ℝ} {M r u v a b c ε : ℝ}

/-- Primitive operations of the undifferentiated recurrence as used
    for phase and cell variables, in left-to-right multiplication order. -/
def ValueStep (y a b c : ℝ) :=
  ∃ r u, Fl (2*y) r ∧ Fl (r*b) u ∧ Fl (u-a) c

structure Values (n : ℕ) (y : ℝ) (p : ℕ → ℝ) : Prop where
  zero : p 0 = 1
  one : p 1 = y
  step : ∀ j, j+2 ≤ n → ValueStep y (p j) (p (j+1)) (p (j+2))

theorem doubled (hy : |y| ≤ 1.2) (hr : Fl (2*y) r) :
    |r-2*y| ≤ 3e-34 ∧ |r| ≤ 3 := by
  have ht := mul_bound (by norm_num : |(2:ℝ)| ≤ 2) hy
  have he := hr.err ht
  exact ⟨he.trans (by norm_num),(transport he ht).trans (by norm_num)⟩

theorem ValueStep.local_error (h : ValueStep y a b c) (hy : |y| ≤ 1.2)
    (ha : |a| ≤ M) (hb : |b| ≤ M) (hm : 1 ≤ M) :
    |c-(2*y*b-a)| ≤ 12e-34*M := by
  obtain ⟨r,u,hr,hu,hc⟩ := h
  obtain ⟨ht,ht'⟩ := doubled hy hr
  have hbb := mul_bound ht' hb
  have he := hu.err hbb
  have hh := Round.chain he (times_bound ht hb)
  have hs : |u-a| ≤ 5*M := (abs_sub _ _).trans
    ((add_le_add (transport he hbb) ha).trans (by linarith only [hm]))
  have hf : |(u-a)-(2*y*b-a)| ≤ 1e-34*(3*M)+1e-40+3e-34*M := by
    rw [sub_sub_sub_cancel_right]; exact hh
  exact (Round.chain (hc.err hs) hf).trans (by linarith only [hm])

theorem cost_mono (hk : k+1 ≤ n) (hr : 1 ≤ R) (he : 0 ≤ E) (hl : 0 ≤ L) :
    (((k:ℝ)+1)^2 * E + k*(k+1:ℝ)/2*L)*R^k ≤
      ((n:ℝ)^2 * E + n^2/2*L)*R^(n-1) := by
  have hp : 0 < R := lt_of_lt_of_le zero_lt_one hr
  have h₁ : (k:ℝ)+1 ≤ n := by exact_mod_cast hk
  have h₂ : (k:ℝ) ≤ n := by linarith only [h₁]
  refine mul_le_mul (add_le_add
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₁ 2) he)
    (mul_le_mul_of_nonneg_right ?_ hl))
    (pow_le_pow_right₀ hr (by omega)) (by positivity) (by positivity)
  rw [sq]
  exact div_le_div_of_nonneg_right
    (mul_le_mul h₂ h₁ (by positivity) (by positivity)) (by norm_num)

theorem Values.bounds (h : Values n y p) (hx : Region R x) (hy : Region R y)
    (hy' : |y| ≤ 1.2) (he : |y-x| ≤ E) (hm : 1 ≤ M)
    (hl : 12e-34*M ≤ L) (hcost : ((n:ℝ)^2*E + n^2/2*L)*R^(n-1) ≤ ε)
    (hc : R^n+ε ≤ M) (hk : k ≤ n) :
    |p k-cheb k x| ≤ ε ∧ |p k| ≤ M := by
  have hE := (abs_nonneg _).trans he
  have hL : 0 ≤ L := by linarith only [hm,hl]
  have hR := hx.positive
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hh : |p k-cheb k x| ≤ ε := by
      cases k with
      | zero =>
        rw [h.zero,cheb,sub_self,abs_zero]
        exact le_trans (by positivity) hcost
      | succ k =>
        refine (propagated hx hy he hL h.zero h.one ?_).trans
          ((cost_mono hk hx.low hE hL).trans hcost)
        intro j hj
        exact ((h.step _ (by omega : j+2 ≤ n)).local_error hy'
          (ih j (by omega) (by omega)).2 (ih (j+1) (by omega) (by omega)).2 hm).trans hl
    refine ⟨hh,(transport hh (hx.first k)).trans ?_⟩
    linarith only [hc,pow_le_pow_right₀ hx.low hk]

end Wits.Gaussian.V14.Interpolation.Bernstein.Recurrence

end
end

-- V14NewGramBernsteinTangent 1f6411bc76c8a5b381d1ad06e1de475a9dd7f882a7ed814f3ac608ae50fd80c4
section
open Finset Real
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Recurrence
set_option maxRecDepth 15000
set_option maxHeartbeats 2700000
set_option Elab.async false
variable {x y R E L : ℝ} {n k : ℕ}

open Round
variable {d t : ℝ} {f : ℝ → ℝ}

/-- Differentiated recurrence with initial derivative d. -/
def tangent (x d : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => d
  | j+2 => 2*x*tangent x d (j+1) + 2*d*cheb (j+1) x - tangent x d j

theorem tangent_step (x d : ℝ) (j : ℕ) :
    tangent x d (j+2) =
      2*x*tangent x d (j+1) + 2*d*cheb (j+1) x - tangent x d j := by rw [tangent]

theorem tangent_deriv (hf : HasDerivAt f d t) (n : ℕ) :
    HasDerivAt (fun x => cheb n (f x)) (tangent (f t) d n) t := by
  induction n using Nat.twoStepInduction with
  | zero => simpa only [cheb,tangent] using hasDerivAt_const t (1:ℝ)
  | one => exact hf
  | more j h₀ h₁ =>
    simp only [cheb_step j,tangent_step _ _ j]
    convert (((hf.const_mul 2).mul h₁).sub h₀) using 1
    ring

theorem Region.tangent_bound (h : Region R x) (d : ℝ) (n : ℕ) :
    |tangent x d n| ≤ n^2 * R^(n-1)*|d| := by
  cases n with
  | zero => simp [tangent]
  | succ n =>
    have hv : tangent x d 0 = 0 := rfl
    have hf (j : ℕ) (_ : j < n) :
        |drive x (tangent x d) (j+1)| ≤ 2*|d| * R^(j+1)+0 := by
      rw [drive,tangent_step,show ∀ a b c : ℝ, a+b-c-(a-c)=b by intros;ring,add_zero]
      exact mul_bound (mul_bound (by norm_num : |(2:ℝ)| ≤ 2) (le_refl |d|)) (h.first _)
    have he := driven h hv (show |tangent x d 1| ≤ |d| from le_rfl) (le_refl (0:ℝ)) hf
    rw [Nat.add_sub_cancel]
    push_cast
    exact he.trans_eq (by ring)

theorem Region.uniform_tangent (h : Region R x) (hd : |d| ≤ E) (hk : k ≤ n) :
    |tangent x d k| ≤ n^2 * R^(n-1)*E := by
  have hp := h.positive
  refine (h.tangent_bound d k).trans (mul_le_mul (mul_le_mul ?_ ?_
    (by positivity) (by positivity)) hd (abs_nonneg _) (by positivity))
  · exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hk) _
  exact pow_le_pow_right₀ h.low (by omega)

theorem unit_tangent (hx : |x| ≤ 1) (d : ℝ) (n : ℕ) :
    |tangent x d n| ≤ n^2 * |d| := by
  have hh : Region 1 x := ⟨le_rfl,by linarith only [hx]⟩
  simpa only [one_pow,mul_one] using hh.tangent_bound d n

end Wits.Gaussian.V14.Interpolation.Bernstein.Recurrence

end
end

-- V14NewGramBernsteinRateStep d8d41acaa3ff031405c3d144224a2c1d6188ecbc6e94e7f818a6f70bc894ca42
section
open Finset Real
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Recurrence
set_option maxRecDepth 15000
set_option maxHeartbeats 2700000
set_option Elab.async false
variable {x y R E L : ℝ} {n k : ℕ}

open Round
variable {D d A P q M a b c r u z ε : ℝ} {p v : ℕ → ℝ}

/-- Operations of the velocity recurrence. D denotes the programmed
    coefficient, for instance a separate rounded evaluation of 4/d. -/
def RateStep (y D u a b c : ℝ) :=
  ∃ r s t w, Fl (2*y) r ∧ Fl (r*b) s ∧ Fl (D*u) t ∧ Fl (s+t) w ∧ Fl (w-a) c

structure Rates (n : ℕ) (y D : ℝ) (p v : ℕ → ℝ) : Prop where
  zero : v 0 = 0
  step : ∀ j, j+2 ≤ n → RateStep y D (p (j+1)) (v j) (v (j+1)) (v (j+2))

theorem Rates.prefix (h : Rates n y D p v) (hk : k ≤ n) : Rates k y D p v :=
  ⟨h.zero,fun j hj => h.step j (hj.trans hk)⟩

theorem RateStep.local_error (h : RateStep y D u a b c) (hy : |y| ≤ 1.2)
    (ha : |a| ≤ M) (hb : |b| ≤ M) (hu : |D*u| ≤ M) (hm : 1 ≤ M) :
    |c-(2*y*b+D*u-a)| ≤ 24e-34*M := by
  obtain ⟨r,s,t,w,hr,hs,ht,hw,hc⟩ := h
  obtain ⟨hr₁,hr₂⟩ := doubled hy hr
  have hbb := mul_bound hr₂ hb
  have hs₁ := hs.err hbb
  have ht₁ := ht.err hu
  have hs₂ := Round.chain hs₁ (times_bound hr₁ hb)
  have hs₃ : |s+t| ≤ 5*M := (binary_sum (transport hs₁ hbb) (transport ht₁ hu)).trans
    (by linarith only [hm])
  have hwt := hw.err hs₃
  have hwa : |w-a| ≤ 7*M := (abs_sub _ _).trans
    ((add_le_add (transport hwt hs₃) ha).trans (by linarith only [hm]))
  have hst := binary_sum hs₂ ht₁
  rw [show s-2*y*b+(t-D*u) = s+t-(2*y*b+D*u) by ring] at hst
  have hh := Round.chain hwt hst
  have he := hc.err hwa
  rw [show w-(2*y*b+D*u)=w-a-(2*y*b+D*u-a) by ring] at hh
  exact (Round.chain he hh).trans (by linarith only [hm])

theorem RateStep.forcing (h : RateStep y D (p (k+1)) (v k) (v (k+1)) (v (k+2)))
    (hy : |y| ≤ 1.2) (he : |y-x| ≤ E) (hd : |D-2*d| ≤ q)
    (hP : |p (k+1)| ≤ P) (hM : |D| * P ≤ M) (hp : |p (k+1)-cheb (k+1) x| ≤ A)
    (hv : |v k| ≤ M) (hv' : |v (k+1)| ≤ M) (hm : 1 ≤ M) :
    |drive x (fun j => v j - tangent x d j) (k+1)| ≤
      (24e-34+2*E)*M + q*P + 2*|d| * A := by
  have hu := (mul_bound (le_refl |D|) hP).trans hM
  have hr := h.local_error hy hv hv' hu hm
  have hs := mul_bound (mul_bound (by norm_num : |(2:ℝ)| ≤ 2) he) hv'
  have ht := mul_bound hd hP
  have hw := mul_bound (mul_bound (by norm_num : |(2:ℝ)| ≤ 2) (le_refl |d|)) hp
  have hh := binary_sum (binary_sum (binary_sum hr hs) ht) hw
  rw [drive,tangent_step]
  convert hh using 1
  · congr 1
    ring
  · ring

theorem Rates.bound (h : Rates n y D p v) (hx : Region R x) (hy : |y| ≤ 1.2)
    (he : |y-x| ≤ E) (hd : |D-2*d| ≤ q) (hz : |v 1-d| ≤ z)
    (hP : ∀ i ≤ n, |p i-cheb i x| ≤ A ∧ |p i| ≤ P)
    (hD : |D| * P ≤ M) (hm : 1 ≤ M) (hl : 0 ≤ L)
    (hf : (24e-34+2*E)*M + q*P + 2*|d| * A ≤ L)
    (hcost : ((n:ℝ)^2*z + n^2/2*L)*R^(n-1) ≤ ε)
    (hc : n^2*R^(n-1)*|d| + ε ≤ M) (hk : k ≤ n) :
    |v k-tangent x d k| ≤ ε ∧ |v k| ≤ M := by
  have hR := hx.positive
  have hZ := (abs_nonneg _).trans hz
  let w := fun j => v j - tangent x d j
  have hw : w 0 = 0 := by simp [w,tangent,h.zero]
  have hw' : |w 1| ≤ z := hz
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hh : |v k-tangent x d k| ≤ ε := by
      cases k with
      | zero =>
        change |w 0| ≤ _
        rw [hw,abs_zero]
        exact le_trans (by positivity) hcost
      | succ k =>
        refine (driven hx hw hw' hl (n:=k) ?_).trans ((cost_mono hk hx.low hZ hl).trans hcost)
        intro j hj
        obtain ⟨h₀,h₁⟩ := hP (j+1) (by omega)
        have hu := (h.step _ (by omega : j+2 ≤ n)).forcing hy he hd h₁ hD h₀
          (ih j (by omega) (by omega)).2 (ih (j+1) (by omega) (by omega)).2 hm
        exact hu.trans (hf.trans (le_add_of_nonneg_left (by positivity)))
    refine ⟨hh,(transport hh (hx.uniform_tangent (le_refl |d|) hk)).trans ?_⟩
    linarith only [hc]

end Wits.Gaussian.V14.Interpolation.Bernstein.Recurrence

end
end

-- V14NewGramBernsteinBasis b6edbd8708347c9f72a055711589a6ac6b2496024218781c73950091309cd9bf
section
open Finset Real
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Recurrence
set_option maxRecDepth 15000
set_option maxHeartbeats 2700000
set_option Elab.async false
variable {x y R E L : ℝ} {n k : ℕ}

open Round
variable {p : ℕ → ℝ}

theorem Values.prefix (h : Values n y p) (hk : k ≤ n) : Values k y p :=
  ⟨h.zero,h.one,fun j hj => h.step j (hj.trans hk)⟩

theorem Values.phase (h : Values 20 y p) (hx : |x| ≤ 1.05)
    (he : |y-x| ≤ 1e-30) (hk : k ≤ 20) :
    |p k-cheb k x| ≤ 3e-25 ∧ |p k| ≤ 700 := by
  have hy := (transport he hx).trans (by norm_num : (1e-30:ℝ)+1.05 ≤ 1.0500000001)
  exact h.bounds (certified (hx.trans (by norm_num))) (certified hy) (hy.trans (by norm_num))
    he (by norm_num) (L:=12e-34*700) le_rfl (by norm_num) (by norm_num) hk

theorem Values.phase8 (h : Values 8 y p) (hx : |x| ≤ 1.05)
    (he : |y-x| ≤ 1e-30) (hk : k ≤ 8) :
    |p k-cheb k x| ≤ 7e-28 ∧ |p k| ≤ 20 := by
  have hy := (transport he hx).trans (by norm_num : (1e-30:ℝ)+1.05 ≤ 1.0500000001)
  exact h.bounds (certified (hx.trans (by norm_num))) (certified hy) (hy.trans (by norm_num))
    he (by norm_num) (L:=12e-34*20) le_rfl (by norm_num) (by norm_num) hk

theorem Values.local_phase (h : Values 4 y p) (hx : |x| ≤ 1)
    (he : |y-x| ≤ 1.1e-30) (hk : k ≤ 4) :
    |p k-cheb k x| ≤ 2e-29 ∧ |p k| ≤ 2 := by
  have hy := (transport he hx).trans (by norm_num : (1.1e-30:ℝ)+1 ≤ 1+1e-25)
  exact h.bounds (rounded_unit (hx.trans (by norm_num))) (rounded_unit hy) (hy.trans (by norm_num))
    he (by norm_num) (L:=12e-34*2) le_rfl (by norm_num) (by norm_num) hk

theorem Values.cell (h : Values 10 y p) (hx : |x| ≤ 1)
    (he : |y-x| ≤ 4e-32) (hk : k ≤ 10) :
    |p k-cheb k x| ≤ 5e-30 ∧ |p k| ≤ 2 := by
  have hy := (transport he hx).trans (by norm_num : (4e-32:ℝ)+1 ≤ 1+1e-25)
  exact h.bounds (rounded_unit (hx.trans (by norm_num))) (rounded_unit hy) (hy.trans (by norm_num))
    he (by norm_num) (L:=12e-34*2) le_rfl (by norm_num) (by norm_num) hk

theorem Values.extension (h : Values 10 y p) (hx : |x| ≤ 1.15)
    (he : |y-x| ≤ 1e-30) (hk : k ≤ 10) :
    |p k-cheb k x| ≤ 1e-25 ∧ |p k| ≤ 1100 := by
  have hy := (transport he hx).trans (by norm_num : (1e-30:ℝ)+1.15 ≤ 1.2)
  have hx' : Region 2 x := ⟨by norm_num,by linarith only [hx]⟩
  have hy' : Region 2 y := ⟨by norm_num,by linarith only [hy]⟩
  exact h.bounds hx' hy' hy he (by norm_num) (L:=12e-34*1100) le_rfl
    (by norm_num) (by norm_num) hk

theorem recurrence20 (hx : |x| ≤ 1.05) (he : |y-x| ≤ 1e-30)
    (hp : p 0 = 1) (hp' : p 1 = y)
    (hf : ∀ j, j+2 ≤ 20 → |p (j+2)-(2*y*p (j+1)-p j)| ≤ 1e-29)
    (hk : k ≤ 20) : |p k-cheb k x| < 4e-24 := by
  have hy := (transport he hx).trans (by norm_num : (1e-30:ℝ)+1.05 ≤ 1.0500000001)
  cases k with
  | zero => norm_num [hp,cheb]
  | succ k =>
    have h₀ := certified (hx.trans (by norm_num))
    have hh := propagated h₀ (certified hy) he (by norm_num : (0:ℝ) ≤ 1e-29)
      hp hp' (n:=k) (fun j hj => hf j (by omega))
    exact hh.trans_lt ((cost_mono hk h₀.low (by norm_num) (by norm_num)).trans_lt (by norm_num))

end Wits.Gaussian.V14.Interpolation.Bernstein.Recurrence

end
end

-- V14NewGramBernsteinSpeeds 8e72b48e0f83942054c872f4b9a7fd94a5b4ab2f64f3b3c50dfd7311fdbee738
section
open Finset Real
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Recurrence
set_option maxRecDepth 15000
set_option maxHeartbeats 2700000
set_option Elab.async false
variable {x y R E L : ℝ} {n k : ℕ}

open Round
variable {D d : ℝ} {p v : ℕ → ℝ}

theorem Rates.phase (h : Rates 20 y D p v) (hp : Values 20 y p)
    (hx : |x| ≤ 1.05) (he : |y-x| ≤ 1e-30) (hd : |d| ≤ 1)
    (hd' : |D-2*d| ≤ 1e-32) (hz : |v 1-d| ≤ 1e-32) (hk : k ≤ 20) :
    |v k-tangent x d k| ≤ 1e-19 ∧ |v k| ≤ 2e5 := by
  have hy := (transport he hx).trans (by norm_num : (1e-30:ℝ)+1.05 ≤ 1.2)
  have hr : Region 1.38 x := ⟨by norm_num,by linarith only [hx]⟩
  have hD := transport hd' (mul_bound (by norm_num : |(2:ℝ)| ≤ 2) hd)
  refine h.bound hr hy he hd' hz (fun i hi => hp.phase hx he hi) ?_
    (by norm_num) (L:=1.01e-24) (by norm_num) ?_ (by norm_num) ?_ hk
  · linarith only [hD]
  · linarith only [hd]
  · norm_num
    linarith only [hd]

theorem Rates.phase8 (h : Rates 8 y D p v) (hp : Values 8 y p)
    (hx : |x| ≤ 1.05) (he : |y-x| ≤ 1e-30) (hd : |d| ≤ 6.25)
    (hd' : |D-2*d| ≤ 1e-32) (hz : |v 1-d| ≤ 1e-32) (hk : k ≤ 8) :
    |v k-tangent x d k| ≤ 6e-24 ∧ |v k| ≤ 4000 := by
  have hy := (transport he hx).trans (by norm_num : (1e-30:ℝ)+1.05 ≤ 1.2)
  have hr : Region 1.38 x := ⟨by norm_num,by linarith only [hx]⟩
  have hD := transport hd' (mul_bound (by norm_num : |(2:ℝ)| ≤ 2) hd)
  refine h.bound hr hy he hd' hz (fun i hi => hp.phase8 hx he hi) ?_
    (by norm_num) (L:=1.7e-26) (by norm_num) ?_ (by norm_num) ?_ hk
  · linarith only [hD]
  · linarith only [hd]
  · norm_num
    linarith only [hd]

theorem Rates.local_phase (h : Rates 4 y D p v) (hp : Values 4 y p)
    (hx : |x| ≤ 1) (he : |y-x| ≤ 1.1e-30) (hd : |d| ≤ 250)
    (hd' : |D-2*d| ≤ 1e-32) (hz : |v 1-d| ≤ 1e-32) (hk : k ≤ 4) :
    |v k-tangent x d k| ≤ 2e-25 ∧ |v k| ≤ 5000 := by
  have hy := (transport he hx).trans (by norm_num : (1.1e-30:ℝ)+1 ≤ 1.2)
  have hr : Region (1+1e-12) x := ⟨by norm_num,by linarith only [hx]⟩
  have hD := transport hd' (mul_bound (by norm_num : |(2:ℝ)| ≤ 2) hd)
  refine h.bound hr hy he hd' hz (fun i hi => hp.local_phase hx he hi) ?_
    (by norm_num) (L:=2.2e-26) (by norm_num) ?_ (by norm_num) ?_ hk
  · linarith only [hD]
  · linarith only [hd]
  · norm_num
    linarith only [hd]

theorem Rates.cell (h : Rates 10 y D p v) (hp : Values 10 y p)
    (hx : |x| ≤ 1) (he : |y-x| ≤ 4e-32) (hd : |d| ≤ 1)
    (hd' : |D-2*d| ≤ 1e-32) (hz : |v 1-d| ≤ 1e-32) (hk : k ≤ 10) :
    |v k-tangent x d k| ≤ 1.1e-27 ∧ |v k| ≤ 120 := by
  have hy := (transport he hx).trans (by norm_num : (4e-32:ℝ)+1 ≤ 1.2)
  have hr : Region (1+1e-12) x := ⟨by norm_num,by linarith only [hx]⟩
  have hD := transport hd' (mul_bound (by norm_num : |(2:ℝ)| ≤ 2) hd)
  refine h.bound hr hy he hd' hz (fun i hi => hp.cell hx he hi) ?_
    (by norm_num) (L:=2e-29) (by norm_num) ?_ (by norm_num) ?_ hk
  · linarith only [hD]
  · linarith only [hd]
  · norm_num
    linarith only [hd]

theorem Rates.extension (h : Rates 10 y D p v) (hp : Values 10 y p)
    (hx : |x| ≤ 1.15) (he : |y-x| ≤ 1e-30) (hd : |d| ≤ 1)
    (hd' : |D-2*d| ≤ 1e-32) (hz : |v 1-d| ≤ 1e-32) (hk : k ≤ 10) :
    |v k-tangent x d k| ≤ 8e-21 ∧ |v k| ≤ 52000 := by
  have hy := (transport he hx).trans (by norm_num : (1e-30:ℝ)+1.15 ≤ 1.2)
  have hr : Region 2 x := ⟨by norm_num,by linarith only [hx]⟩
  have hD := transport hd' (mul_bound (by norm_num : |(2:ℝ)| ≤ 2) hd)
  refine h.bound hr hy he hd' hz (fun i hi => hp.extension hx he hi) ?_
    (by norm_num) (L:=3.1e-25) (by norm_num) ?_ (by norm_num) ?_ hk
  · linarith only [hD]
  · linarith only [hd]
  · norm_num
    linarith only [hd]





end Wits.Gaussian.V14.Interpolation.Bernstein.Recurrence

end
end

-- V14NewGramBernsteinPosition 0cd26bd1f2d5399cc58dc6351dd60f720f65dc902dcf9edd4908266a507510d7
section
open Finset Real
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Tables
set_option maxRecDepth 21000
set_option maxHeartbeats 3100000
set_option Elab.async false
open Round Arithmetic
variable {k n : ℕ} {l : List ℤ} {p : Outer.Polynomial}
    {s t u v A B E D M : ℝ} {P F Q R : ℕ → ℝ} {δ X y x : ℝ}

open Recurrence
variable {z w d : ℝ}

def valuesAt (x : ℝ) (k : ℕ) := cheb k x

theorem total_trial (x z : ℝ) (k : ℕ) (p : Outer.Polynomial) :
    total (productValue (valuesAt x) (valuesAt z)) k p =
    Outer.evaluate z (Outer.evaluate x Outer.ordinate 0) k p := by
  induction p generalizing k with
  | nil => rfl
  | cons l p ih =>
    rw [total,Outer.evaluate,ih,same_cheb,productValue,valuesAt]
    exact congrArg (fun a => cheb k z*a + Outer.evaluate z (Outer.evaluate x Outer.ordinate 0)
      (k+1) p) (real_dot _ _ _)

theorem weighted_cell (hz : |z| ≤ 1.15) (hQ : ∀ j ≤ 10, |Q j-cheb j z| ≤ E)
    (he : E ≤ 1) (j : ℕ) (hj : j ≤ 10) :
    |Q j| ≤ 2*2^j ∧ |Q j-valuesAt z j| ≤ E := by
  have hr : Region 2 z := ⟨by norm_num,by linarith only [hz]⟩
  have hh := transport (hQ j hj) (hr.first j)
  exact ⟨by linarith only [hh,he,show 1 ≤ (2:ℝ)^j from one_le_pow₀ (by norm_num)],hQ j hj⟩

theorem signal_position (h : Accumulate (ProductTrace P Q) t 0 (-s) p)
    (hf : profile n p = true) (hp : Readings n P (valuesAt x) 3e-25 700)
    (hq : Values 10 w Q) (hz : |z| ≤ 1.15) (hw : |w-z| ≤ 1e-30)
    (hd : |d| ≤ 3.4) (hs : |s-d| ≤ 1e-30) :
    |t-(Outer.trial p x z-d)| < 1e-20 := by
  have h₀ := weighted_cell hz (fun j hj => (hq.extension hz hw hj).1) (by norm_num)
  have h₁ := product_estimate hp h₀ (by norm_num) (by norm_num) (by norm_num)
    (B:=80000) (D:=8e-23) (by norm_num) (by norm_num)
  have h₂ := h.cell hf h₁ (by norm_num) (by norm_num)
    (by rw [abs_neg];exact (transport hs hd).trans (by norm_num))
  rw [total_trial,←Outer.trial] at h₂
  have h₃ : |-s+Outer.trial p x z-(Outer.trial p x z-d)| ≤ 1e-30 := by
    rw [show -s+Outer.trial p x z-(Outer.trial p x z-d)=d-s by ring,abs_sub_comm];exact hs
  exact (Round.chain h₂ h₃).trans_lt (by norm_num)

theorem pin_position (h : Accumulate (ProductTrace P Q) t 0 (-s) p)
    (hf : profile 4 p = true) (hp : Values 4 y P) (hx : |x| ≤ 1) (hy : |y-x| ≤ 1.1e-30)
    (hq : Values 10 w Q) (hz : |z| ≤ 1) (hw : |w-z| ≤ 4e-32)
    (hd : |d| ≤ 0.004) (hs : |s-d| ≤ 1e-30) :
    |t-(Outer.trial p x z-d)| < 1e-26 := by
  have h₀ := weighted_cell (hz.trans (by norm_num))
    (fun j hj => (hq.cell hz hw hj).1) (by norm_num)
  have h₁ := product_estimate (show Readings 4 P (valuesAt x) 2e-29 2 from
    fun _ hk => hp.local_phase hx hy hk) h₀ (by norm_num) (by norm_num) (by norm_num)
    (B:=400) (D:=6e-29) (by norm_num) (by norm_num)
  have h₂ := h.cell hf h₁ (by norm_num) (by norm_num)
    (by rw [abs_neg];exact (transport hs hd).trans (by norm_num))
  rw [total_trial,←Outer.trial] at h₂
  have h₃ : |-s+Outer.trial p x z-(Outer.trial p x z-d)| ≤ 1e-30 := by
    rw [show -s+Outer.trial p x z-(Outer.trial p x z-d)=d-s by ring,abs_sub_comm];exact hs
  exact (Round.chain h₂ h₃).trans_lt (by norm_num)

end Wits.Gaussian.V14.Interpolation.Bernstein.Tables

end
end

-- V14NewGramBernsteinCutData 4fe2faf9d96012a0b847f9fa6c2993b054ec561141826983f52fe6385cde8116
section
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Tables
set_option maxHeartbeats 12000000
set_option maxRecDepth 27000
set_option Elab.async false

def cutDen := 200^20*Outer.scale

def valueWeight (r k : ℕ) :=
  if k=1 then r*200^19 else 276^k*200^(20-k)

def speedWeight (d k : ℕ) :=
  d*k^2*276^(k-1)*200^(20-(k-1))

def charge (f : ℕ → ℕ) (k : ℕ) : List ℤ → ℕ
  | [] => 0
  | a::l => f k*a.natAbs + charge f (k+1) l

def speedCheck (d : ℕ) (l : List ℤ) :=
  decide (charge (speedWeight d) 0 l < 1340*cutDen)

def valueCheck (r hi : ℕ) (l : List ℤ) :=
  decide (100*charge (valueWeight r) 0 l < hi*cutDen)

def lowerCheck (r lo : ℕ) (l : List ℤ) :=
  decide (((lo*cutDen+100*charge (valueWeight r) 0 l:ℕ):ℤ) <
    200*l.headD 0*(200:ℤ)^20)

def difference (a b : List ℤ) := List.zipWith (·-·) b a

def lensCheck (r d lo hi : ℕ) (a b : List ℤ) :=
  let l := difference a b
  speedCheck d l && valueCheck r hi l && lowerCheck r lo l

def cutPack {n : ℕ} (r d hi : ℕ) (lo : Fin n → ℕ) (c : Fin (n+1) → List ℤ) :=
  (List.finRange (n+1)).all (fun i => speedCheck d (c i) && valueCheck r 5000 (c i)) &&
    (List.finRange n).all
      (fun i => lensCheck r d (lo i) hi (c i.castSucc) (c i.succ))

def panel12 (i : Fin 12) := if i=0 ∨ i=11 then 348 else 650
def target12 (i : Fin 12) := if i=0 ∨ i=11 then 352 else 650

theorem cut12 : cutPack 210 608 1220 panel12 Outer.Arc.cuts = true :=
  by decide +kernel
theorem targetCut12 : cutPack 209 608 1220 target12 Outer.Arc.cuts = true :=
  by decide +kernel
theorem cutWide : cutPack 210 6250 928 (fun _ : Fin 13 => 658) Outer.Wide13.cuts = true :=
  by decide +kernel
theorem cutLocal : cutPack 210 250000 904 (fun _ : Fin 13 => 658) Outer.Local13.cuts = true :=
  by decide +kernel

end Wits.Gaussian.V14.Interpolation.Bernstein.Tables

end
end

-- V14NewGramBernsteinCutWeights fed7a98b92cbc62b6ec8895d8ee487ebe92fda6bb1bca5d97f64ea09d6ba2d79
section
open Finset Real
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Tables
set_option maxRecDepth 21000
set_option maxHeartbeats 3100000
set_option Elab.async false
open Round
variable {k n : ℕ} {l : List ℤ} {p : Outer.Polynomial}
    {s t u v A B E D M : ℝ} {P F Q R : ℕ → ℝ} {δ X y x : ℝ}

open Recurrence
variable {z w d : ℝ}

variable {r m h a b : ℕ} {f : ℕ → ℕ} {c e : List ℤ}

theorem charge_bound (hl : l.length+k ≤ 21)
    (hf : ∀ j ≤ 20, |F j| ≤ (f j:ℝ)/m) :
    |exactDot F k l| ≤ (charge f k l:ℝ)/(m*Outer.scale:ℝ) := by
  induction l generalizing k with
  | nil => simp [exactDot,charge]
  | cons a l ih =>
    rw [List.length_cons] at hl
    rw [exactDot,charge,Nat.cast_add,add_div]
    refine binary_sum ?_ (ih (by omega))
    have he : (↑(f k * a.natAbs):ℝ)/(m*Outer.scale:ℝ) =
        ((f k:ℝ)/m)*|Outer.ordinate a| := by
      rw [Nat.cast_mul,Outer.ordinate,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) Outer.scale),
        Nat.cast_natAbs,Int.cast_abs]
      ring
    rw [he]
    exact mul_bound (hf _ (by omega)) le_rfl

theorem value_weight (hx : |x| ≤ 1.05) (hr : |x| ≤ (r:ℝ)/200)
    (j : ℕ) (hj : j ≤ 20) :
    |valuesAt x j| ≤ (valueWeight r j:ℝ)/(↑((200:ℕ)^20):ℝ) := by
  by_cases h₀ : j=1
  · rw [h₀,valueWeight,if_pos rfl,valuesAt,cheb]
    convert hr using 1
    push_cast;ring
  have he : (200:ℝ)^(20-j)=200^20/200^j := by
    rw [eq_div_iff (by positivity),←pow_add,Nat.sub_add_cancel hj]
  rw [valueWeight,if_neg h₀]
  refine ((Recurrence.certified (hx.trans (by norm_num))).first j).trans ?_
  rw [show (1.38:ℝ) = 276/200 by norm_num,div_pow]
  push_cast
  rw [he]
  exact le_of_eq (by ring)

theorem rate_weight (hx : |x| ≤ 1.05) (hd : |d| ≤ (a:ℝ)/1000)
    (j : ℕ) (hj : j ≤ 20) :
    |tangent x d j| ≤ (speedWeight a j:ℝ)/(Nat.cast (1000*200^20):ℝ) := by
  have he : (200:ℝ)^(20-(j-1))=200^20/200^(j-1) := by
    rw [eq_div_iff (by positivity),←pow_add,Nat.sub_add_cancel (by omega : j-1 ≤ 20)]
  refine ((Recurrence.certified (hx.trans (by norm_num))).tangent_bound d j).trans ?_
  rw [speedWeight,show (1.38:ℝ) = 276/200 by norm_num,div_pow]
  push_cast
  rw [he]
  have hh := mul_le_mul_of_nonneg_right hd
    (show 0 ≤ (j:ℝ)^2*(276^(j-1)/200^(j-1)) by positivity)
  rw [mul_comm _ |d|]
  exact hh.trans (le_of_eq (by ring))

theorem charge_value (hl : l.length = 21)
    (hx : |x| ≤ 1.05) (hr : |x| ≤ (r:ℝ)/200) :
    |exactDot (valuesAt x) 0 l| ≤ (charge (valueWeight r) 0 l:ℝ)/cutDen := by
  rw [cutDen,Nat.cast_mul]
  exact charge_bound (by omega) (value_weight hx hr)

theorem charge_lower (hl : l.length = 21)
    (hx : |x| ≤ 1.05) (hr : |x| ≤ (r:ℝ)/200) :
    2*Outer.ordinate (l.headD 0) - exactDot (valuesAt x) 0 l ≤
      (charge (valueWeight r) 0 l:ℝ)/cutDen := by
  cases l with
  | nil => simp at hl
  | cons a l =>
    rw [List.length_cons] at hl
    rw [exactDot,valuesAt,cheb,one_mul,List.headD_cons,charge,Nat.cast_add,add_div]
    have hh := charge_bound (l:=l) (k:=1) (by omega) (value_weight hx hr)
    have he : (↑(valueWeight r 0*a.natAbs):ℝ)/cutDen = |Outer.ordinate a| := by
      rw [Outer.ordinate,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) Outer.scale),cutDen,Nat.cast_mul,
        Nat.cast_mul,Nat.cast_natAbs,Int.cast_abs]
      norm_num [valueWeight,Outer.scale]
      ring
    rw [he,cutDen,Nat.cast_mul]
    linarith only [(abs_le.mp hh).1,le_abs_self (Outer.ordinate a)]

theorem charge_speed (hl : l.length = 21) (hx : |x| ≤ 1.05) (hd : |d| ≤ (a:ℝ)/1000)
    (hc : speedCheck a l = true) :
    |exactDot (tangent x d) 0 l| < 1.34 := by
  simp only [speedCheck,decide_eq_true_eq] at hc
  have hh : (charge (speedWeight a) 0 l:ℝ) < 1340*cutDen := by exact_mod_cast hc
  refine (charge_bound (by omega : l.length+0 ≤ 21) (rate_weight hx hd)).trans_lt ?_
  rw [div_lt_iff₀ (by norm_num [Outer.scale])]
  rw [cutDen,Nat.cast_mul] at hh
  push_cast at hh ⊢
  linarith only [hh]

end Wits.Gaussian.V14.Interpolation.Bernstein.Tables

end
end

-- V14NewGramBernsteinCutGeometry 777d7c7bb6664a9414475713a56b0813249077273a232d04faa2b18d0ddd10e1
section
open Finset Real
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Tables
set_option maxRecDepth 21000
set_option maxHeartbeats 3100000
set_option Elab.async false
open Round
variable {k n : ℕ} {l : List ℤ} {p : Outer.Polynomial}
    {s t u v A B E D M : ℝ} {P F Q R : ℕ → ℝ} {δ X y x : ℝ}

open Recurrence
variable {z w d : ℝ}

variable {r m h a b : ℕ} {f : ℕ → ℕ} {c e : List ℤ}

theorem difference_size (h : c.length=e.length) : (difference c e).length=c.length := by
  simp [difference,h]

theorem difference_exact (F : ℕ → ℝ) (k : ℕ) (h : c.length=e.length) :
    exactDot F k (difference c e) = exactDot F k e - exactDot F k c := by
  induction c generalizing k e with
  | nil =>
    have : e=[] := List.length_eq_zero_iff.mp h.symm
    simp [this,difference,exactDot]
  | cons a c ih =>
    cases e with
    | nil => simp at h
    | cons b e =>
      have hh : difference (a::c) (b::e) = (b-a)::difference c e := rfl
      rw [hh,exactDot,exactDot,exactDot,ih _ (by simpa using h)]
      unfold Outer.ordinate
      push_cast
      ring

theorem checked_value (hl : l.length=21) (hx : |x| ≤ 1.05) (hr : |x| ≤ (r:ℝ)/200)
    (hh : valueCheck r h l = true) :
    |exactDot (valuesAt x) 0 l| < (h:ℝ)/100 := by
  simp only [valueCheck,decide_eq_true_eq] at hh
  have hs : 100*(charge (valueWeight r) 0 l:ℝ) < (h:ℝ)*cutDen := by exact_mod_cast hh
  refine (charge_value hl hx hr).trans_lt ?_
  rw [div_lt_div_iff₀ (by norm_num [cutDen,Outer.scale]) (by norm_num)]
  linarith only [hs]

theorem checked_lower (hl : l.length=21) (hx : |x| ≤ 1.05) (hr : |x| ≤ (r:ℝ)/200)
    (hh : lowerCheck r b l = true) :
    (b:ℝ)/100 < exactDot (valuesAt x) 0 l := by
  simp only [lowerCheck,decide_eq_true_eq] at hh
  have hs : (b:ℝ)*cutDen+100*(charge (valueWeight r) 0 l:ℝ) < 200*(l.headD 0:ℝ)*200^20 :=
    by exact_mod_cast hh
  have hd : 0 < (cutDen:ℝ) := by norm_num [cutDen,Outer.scale]
  have he : (l.headD 0:ℝ)*200^20 = Outer.ordinate (l.headD 0)*cutDen := by
    unfold Outer.ordinate cutDen
    norm_num [Outer.scale]
    ring
  have he' : (b:ℝ)/100 + (charge (valueWeight r) 0 l:ℝ)/cutDen <
      2*Outer.ordinate (l.headD 0) := by
    have hg : (charge (valueWeight r) 0 l:ℝ)/cutDen < 2*Outer.ordinate (l.headD 0)-(b:ℝ)/100 := by
      rw [div_lt_iff₀ hd]
      linarith only [he,hs]
    linarith only [hg]
  linarith only [he',charge_lower hl hx hr]

def cutPos (x : ℝ) (l : List ℤ) := Outer.evaluate x Outer.ordinate 0 l
def cutVel (x d : ℝ) (l : List ℤ) := exactDot (tangent x d) 0 l

structure CutGeometry {m : ℕ} (x d : ℝ) (hi : ℕ) (lo : Fin m → ℕ)
    (v : Fin (m+1) → List ℤ) : Prop where
  position : ∀ i, |cutPos x (v i)| < 50
  velocity : ∀ i, |cutVel x d (v i)| < 1.34
  length : ∀ i : Fin m, cutPos x (v i.succ)-cutPos x (v i.castSucc) ∈
    Set.Ioo ((lo i:ℝ)/100) ((hi:ℝ)/100)
  variation : ∀ i : Fin m, |cutVel x d (v i.succ)-cutVel x d (v i.castSucc)| < 1.34

theorem cut_geometry {v : Fin (m+1) → List ℤ} {w : Fin m → Outer.Polynomial}
    {lo : Fin m → ℕ} (ht : checked n v w = true) (hp : cutPack r a h lo v = true)
    (hx : |x| ≤ 1.05) (hr : |x| ≤ (r:ℝ)/200) (hd : |d| ≤ (a:ℝ)/1000) :
    CutGeometry x d h lo v := by
  have hv (i) := ((certified ht).1 i).1
  rw [cutPack,Bool.and_eq_true] at hp
  have he (i) : speedCheck a (v i)=true ∧ valueCheck r 5000 (v i)=true := by
    simpa only [Bool.and_eq_true] using List.all_eq_true.mp hp.1 i (List.mem_finRange i)
  have hf (i : Fin m) : speedCheck a (difference (v i.castSucc) (v i.succ))=true ∧
      valueCheck r h (difference (v i.castSucc) (v i.succ))=true ∧
      lowerCheck r (lo i) (difference (v i.castSucc) (v i.succ))=true := by
    have hh := List.all_eq_true.mp hp.2 i (List.mem_finRange i)
    simpa only [lensCheck,Bool.and_eq_true,and_assoc] using hh
  have hl (i : Fin m) : (difference (v i.castSucc) (v i.succ)).length=21 :=
    (difference_size ((hv _).trans (hv _).symm)).trans (hv _)
  have eq (i) : exactDot (valuesAt x) 0 (v i) = cutPos x (v i) := real_dot _ _ _
  constructor
  · intro i
    rw [←eq]
    exact (checked_value (hv _) hx hr (he i).2).trans_le (by norm_num)
  · intro i
    exact charge_speed (hv _) hx hd (he i).1
  · intro i
    rw [←eq,←eq,←difference_exact (valuesAt x) 0 ((hv _).trans (hv _).symm)]
    exact ⟨checked_lower (hl i) hx hr (hf i).2.2,
      lt_of_le_of_lt (le_abs_self _) (checked_value (hl i) hx hr (hf i).2.1)⟩
  · intro i
    unfold cutVel
    rw [←difference_exact (tangent x d) 0 ((hv _).trans (hv _).symm)]
    exact charge_speed (hl i) hx hd (hf i).1

end Wits.Gaussian.V14.Interpolation.Bernstein.Tables

end
end
