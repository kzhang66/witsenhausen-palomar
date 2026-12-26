/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.CP53Actual_T
public import WitsBenchmark.V14NewGramAbstractHolomorphic

@[expose] public section

section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving
open Central Parameters V13.FixedPath
set_option maxHeartbeats 12500000
set_option maxRecDepth 24000
set_option Elab.async false
variable {p : Parameters} {n : ℕ} {s : Bool} {c v : Fin n → ℝ}
    {η ζ β V t L : ℝ}

open Rows
variable {m : ℕ} {C : Fin (m+1) → V13.Flow.Cell} {sel : Fin n → Fin m}
    {B : ℝ → Fin (m+2) → ℝ} {x : ℝ}

structure Partition (L : ℝ) (C : Fin (m+1) → V13.Flow.Cell)
    (B : ℝ → Fin (m+2) → ℝ) : Prop where
  start : ∀ t, B t 0 = -L
  stop : ∀ t, B t (Fin.last (m+1)) = L
  left : ∀ t (i : Fin (m+1)), B t i.castSucc = V13.Flow.left (C i) t
  right : ∀ t (i : Fin (m+1)), B t i.succ = V13.Flow.right (C i) t

theorem ascending (r : Grid C sel c v) (b : Partition L C B)
    (ht : t ∈ Icc (0:ℝ) 1) : Monotone (B t) := by
  refine Fin.monotone_iff_le_succ.mpr fun i => ?_
  rw [b.left,b.right]
  exact (r.ordered t ht i).le

def edges (C : Fin (m+1) → V13.Flow.Cell) (t : ℝ) : Fin (m+2) → ℝ :=
  Fin.cases (V13.Flow.left (C 0) t) (fun i => V13.Flow.right (C i) t)

theorem partition (r : Grid C sel c v) (h₀ : (C 0).l = -L) (h₁ : (C (Fin.last m)).r = L) :
    Partition L C (edges C) := by
  have hr (t : ℝ) (i : Fin (m+1)) :
      edges C t i.succ = V13.Flow.right (C i) t := by simp [edges]
  refine ⟨?_,?_,?_,hr⟩
  · intro t
    simp only [edges,Fin.cases_zero,V13.Flow.left,V13.Flow.cut,r.join.start,h₀,mul_zero,add_zero]
  · intro t
    rw [show Fin.last (m+1) = (Fin.last m).succ from rfl,hr,V13.Flow.right,
      V13.Flow.cut,r.join.stop,h₁,mul_zero,add_zero]
  intro t i
  refine Fin.cases (motive:=fun j => edges C t j.castSucc = V13.Flow.left (C j) t) ?_ (fun k => ?_) i
  · change edges C t 0 = _
    simp only [edges,Fin.cases_zero]
  change edges C t k.castSucc.succ = _
  rw [hr,V13.Flow.common_cut r.join]

end Wits.Gaussian.V14.Outer.Debit.Moving

end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Zone
open Central Parameters MovingPanels
set_option maxRecDepth 32000
set_option maxHeartbeats 29000000
set_option Elab.async false
variable {n m : ℕ} {A : Fin (m+1) → Fin n → ℝ} {l : Fin n → ℝ}

theorem tiny {k : ℤ} (h : MovingPanels.D ≤ 100000000*k) :
    1e-8 ≤ (k:ℝ)/MovingPanels.D := by
  have hh : (MovingPanels.D:ℝ) ≤ 100000000*(k:ℝ) := by exact_mod_cast h
  rw [le_div_iff₀ D_positive]
  linarith only [hh]

theorem local_minimum (i : Fin 11) : 1e-8 ≤ Common.lam i :=
  tiny ((by decide +kernel : ∀ j, MovingPanels.D ≤ 100000000*Common.rawScale j) i)
theorem scalar {x d : ℝ} (hd : 1e-8 ≤ d) (hx : |x| ≤ 1.1) : |x/d| ≤ 1.1e8 := by
  have hp : 0 < d := lt_of_lt_of_le (by norm_num) hd
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
  linarith only [hd,hx]

end Wits.Gaussian.V14.Outer.Debit.Moving.Zone

end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Poly
open V13.FixedPath Phase.Ellipse
set_option maxRecDepth 27000
set_option maxHeartbeats 16000000
set_option Elab.async false

theorem smooth (n : ℕ) : Differentiable ℂ (T n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact differentiable_const _
  | one => exact differentiable_id
  | more n h₀ h₁ =>
    rw [show T (n+2) = fun z => 2*z*T (n+1) z-T n z from rfl]
    exact (((differentiable_const _).mul differentiable_id).mul h₁).sub h₀

theorem decay {z : ℂ} (hz : ‖z‖ ≤ 3.5) (j : ℕ) :
    ‖T j z‖ ≤ (36/5:ℝ)^j := by
  induction j using Nat.twoStepInduction with
  | zero => norm_num [T]
  | one => rw [T,pow_one];exact hz.trans (by norm_num)
  | more j h₀ h₁ =>
    rw [T]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,norm_mul,Complex.norm_ofNat]
    refine le_trans (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hz (by norm_num))
      h₁ (norm_nonneg _) (by norm_num)) h₀) ?_
    simp only [pow_succ]
    linarith only [show (0:ℝ) ≤ (36/5:ℝ)^j by positivity]

def eval (x : ℂ) (t : ℝ) (k : ℕ) (P : Outer.Polynomial) : ℂ :=
  match P with
  | [] => 0
  | c::cs => T k x * (evaluate t ordinate 0 c:ℂ) + eval x t (k+1) cs

def cost (a : Axis) (k : ℕ) (P : Outer.Polynomial) : ℕ :=
  match P with
  | [] => 0
  | c::cs => (36^k*5^(10-k))*summed a Int.natAbs 0 c + cost a (k+1) cs

theorem exact_real (x t : ℝ) (k : ℕ) (P : Outer.Polynomial) :
    eval x t k P = (evaluate x (evaluate t ordinate 0) k P : ℂ) := by
  induction P generalizing k with
  | nil => simp [eval,evaluate]
  | cons c cs ih =>
    rw [eval,evaluate,realT,ih,Complex.ofReal_add,Complex.ofReal_mul]
    have eq : V13.FixedPath.cheb k x = Outer.cheb k x := by
      clear ih; induction k using Nat.twoStepInduction with
      | zero => rfl
      | one => rfl
      | more k h₀ h₁ => rw [V13.FixedPath.cheb,Outer.cheb,h₁,h₀]
    rw [eq]

theorem diff (t : ℝ) (k : ℕ) (P : Outer.Polynomial) :
    Differentiable ℂ (fun x => eval x t k P) := by
  induction P generalizing k with
  | nil => exact differentiable_const _
  | cons c cs ih =>
    exact ((smooth k).mul (differentiable_const _)).add (ih (k+1))

variable {a : Axis} {t : ℝ} {z : ℂ} {P : Outer.Polynomial}

theorem rate (k : ℕ) (hk : k ≤ 10) :
    (36/5:ℝ)^k = ((36^k*5^(10-k):ℕ):ℝ)/((5^10:ℕ):ℝ) := by
  push_cast
  rw [div_pow,div_eq_div_iff (by positivity) (by positivity),mul_assoc,←pow_add,
    Nat.sub_add_cancel hk]
  norm_num

theorem sum_bound (hd : 0 < a.d) (ha : 1 ≤ a.value) (ht : |t| ≤ a.value)
    (hz : ‖z‖ ≤ 3.5) {k : ℕ}
    (hc : ∀ c ∈ P, c.length ≤ a.depth+1) (hlen : P.length+k ≤ 11) :
    ‖eval z t k P‖ ≤ (cost a k P:ℝ)/((5^10*(a.scale*scale):ℕ):ℝ) := by
  induction P generalizing k with
  | nil => simp [eval,cost]
  | cons c cs ih =>
    simp only [List.length_cons] at hlen
    have hi := ih (k:=k+1) (fun r hr => hc r (List.mem_cons_of_mem _ hr)) (by omega)
    have hu : |evaluate t ordinate 0 c| ≤ (summed a Int.natAbs 0 c:ℝ)/((a.scale*scale:ℕ):ℝ) :=
      evaluate_bound hd ha ht (fun x _ => ordinate_le x) (hc c List.mem_cons_self)
    have hh := mul_le_mul ((decay hz k).trans_eq (rate k (by omega))) hu
      (abs_nonneg _) (by positivity)
    rw [div_mul_div_comm,←Nat.cast_mul,←Nat.cast_mul] at hh
    rw [eval,cost,Nat.cast_add,add_div]
    exact (norm_add_le _ _).trans (add_le_add (by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs];exact hh) hi)

def tested (a : Axis) (P : Outer.Polynomial) := decide (
  (P.headD []).length ≤ a.depth+1 ∧
  (∀ c ∈ P.tail, c.length ≤ a.depth+1) ∧ P.tail.length ≤ 10 ∧
  summed a Int.natAbs 0 (P.headD []) < 45 * (a.scale*scale) ∧
  100*cost a 1 P.tail < 181*(5^10*(a.scale*scale)))

theorem checked (hd : 0 < a.d) (ha : 1 ≤ a.value) (ht : |t| ≤ a.value)
    (hz : ‖z‖ ≤ 3.5) (h : tested a P = true) :
    ‖eval z t 0 P‖ < 46.81 ∧ |(eval z t 0 P).im| < 1.81 := by
  simp only [tested,decide_eq_true_eq] at h
  obtain ⟨hh,hc,hn,h₁,h₂⟩ := h
  have hp : 0 < a.scale*scale := by unfold Axis.scale scale; positivity
  have h₀ : |center P t| < 45 := by
    apply lt_of_le_of_lt (evaluate_bound hd ha ht
      (u:=ordinate) (xs:=P.headD []) (k:=0) (fun x _ => ordinate_le x) hh)
    rw [div_lt_iff₀ (by exact_mod_cast hp)]
    exact_mod_cast h₁
  have he : ‖eval z t 1 P.tail‖ < 1.81 := by
    apply lt_of_le_of_lt (sum_bound hd ha ht hz hc (by omega : P.tail.length+1 ≤ 11))
    rw [div_lt_iff₀ (by positivity)]
    have hu := (Nat.cast_lt (α:=ℝ)).mpr h₂
    norm_num only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hu ⊢
    linarith only [hu]
  have hs : eval z t 0 P = (center P t:ℂ) + eval z t 1 P.tail := by
    cases P <;> simp [eval,center,evaluate,T]
  rw [hs]
  constructor
  · refine (norm_add_le _ _).trans_lt ?_
    rw [Complex.norm_real,Real.norm_eq_abs]
    linarith only [h₀,he]
  rw [Complex.add_im,Complex.ofReal_im,zero_add]
  exact (Complex.abs_im_le_norm _).trans_lt he

theorem central : ∀ i, tested phaseB (Local13.cells i) = true := by decide +kernel

end Wits.Gaussian.V14.Outer.Debit.Moving.Poly

end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Poly
open Phase.Ellipse
set_option maxRecDepth 22000
set_option maxHeartbeats 11500000
set_option Elab.async false
variable {x y : ℂ} {P : Outer.Polynomial} {b : Axis} {s : ℝ}

theorem oneMore (hx : ‖x‖ ≤ 1.3) (k : ℕ) :
    ‖T (k+1) x‖ ≤ 2*(36/5:ℝ)^k := by
  induction k with
  | zero => rw [T,pow_zero];linarith only [hx]
  | succ k h =>
    rw [T]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,norm_mul,Complex.norm_ofNat]
    refine le_trans (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hx (by norm_num))
      h (norm_nonneg _) (by norm_num)) (decay (hx.trans (by norm_num)) k)) ?_
    rw [pow_succ]
    linarith only [show (0:ℝ) ≤ (36/5:ℝ)^k by positivity]

theorem scaling (hx : ‖x‖ ≤ 1.3) (hy : ‖y‖ ≤ 1.3) (k : ℕ) :
    ‖T k x - T k y‖ ≤ (36/5:ℝ)^k*(‖x-y‖/(36/5)) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [T];positivity
  | one => rw [T,T,pow_one];linarith
  | more k h₀ h₁ =>
    rw [T,T]
    rw [show 2*x*T (k+1) x - T k x - (2*y*T (k+1) y - T k y) =
      (2*x*(T (k+1) x-T (k+1) y)+2*(x-y)*T (k+1) y)-(T k x-T k y) by ring]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) h₀).trans ?_)
    rw [norm_mul,norm_mul,norm_mul,norm_mul,Complex.norm_ofNat]
    refine (add_le_add (add_le_add
      (mul_le_mul (mul_le_mul_of_nonneg_left hx (by norm_num)) h₁
        (norm_nonneg _) (by norm_num))
      (mul_le_mul_of_nonneg_left (oneMore hy k) (by positivity))) le_rfl).trans ?_
    simp only [pow_succ]
    linarith only [show (0:ℝ) ≤ (36/5:ℝ)^k*‖x-y‖ by positivity]

theorem variation (hd : 0 < b.d) (ha : 1 ≤ b.value) (ht : |s| ≤ b.value)
    (hx : ‖x‖ ≤ 1.3) (hy : ‖y‖ ≤ 1.3) {k : ℕ}
    (hc : ∀ c ∈ P, c.length ≤ b.depth+1) (hlen : P.length+k ≤ 11) :
    ‖eval x s k P - eval y s k P‖ ≤
      (cost b k P:ℝ)/((5^10*(b.scale*scale):ℕ):ℝ) * (‖x-y‖/(36/5)) := by
  induction P generalizing k with
  | nil => simp [eval,cost]
  | cons c cs ih =>
    simp only [List.length_cons] at hlen
    have hi := ih (k:=k+1) (fun r hr => hc r (List.mem_cons_of_mem _ hr)) (by omega)
    have hu : |evaluate s ordinate 0 c| ≤ (summed b Int.natAbs 0 c:ℝ)/((b.scale*scale:ℕ):ℝ) :=
      evaluate_bound hd ha ht (fun z _ => ordinate_le z) (hc c List.mem_cons_self)
    have hw := scaling hx hy k
    rw [rate k (by omega)] at hw
    have hh := mul_le_mul hw hu (abs_nonneg _) (by positivity)
    rw [mul_right_comm,div_mul_div_comm,←Nat.cast_mul,←Nat.cast_mul] at hh
    rw [eval,eval,add_sub_add_comm,←sub_mul,cost,Nat.cast_add,add_div,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs];exact hh) hi)

theorem close (hd : 0 < b.d) (ha : 1 ≤ b.value) (ht : |s| ≤ b.value)
    {u v : ℝ} (hx : |u| ≤ 1.3) (hy : |v| ≤ 1.3) (h : tested b P = true) :
    |Outer.trial P s u - Outer.trial P s v| ≤ 0.26*|u-v| := by
  simp only [tested,decide_eq_true_eq] at h
  obtain ⟨_,hc,hn,_,h₂⟩ := h
  have hp : 0 < b.scale*scale := by unfold Axis.scale scale; positivity
  have hq : (cost b 1 P.tail:ℝ)/((5^10*(b.scale*scale):ℕ):ℝ) < 1.81 := by
    have hh : 100*(cost b 1 P.tail:ℝ) < 181*((5^10*(b.scale*scale):ℕ):ℝ) := by
      exact_mod_cast h₂
    rw [div_lt_iff₀ (by positivity)]
    norm_num only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hh ⊢
    linarith only [hh]
  have hv := variation hd ha ht (x:=(u:ℂ)) (y:=(v:ℂ))
    (by simpa using hx) (by simpa using hy) (k:=1) hc (by omega)
  have he : eval u s 0 P - eval v s 0 P = eval u s 1 P.tail - eval v s 1 P.tail := by
    cases P <;> simp [eval,T]
  rw [←he,exact_real,exact_real,←Complex.ofReal_sub,←Complex.ofReal_sub,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at hv
  unfold Outer.trial
  linarith only [hv,mul_le_mul_of_nonneg_right hq.le (abs_nonneg (u-v)),abs_nonneg (u-v)]

end Wits.Gaussian.V14.Outer.Debit.Moving.Poly

end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase.Ellipse.Motion
set_option maxRecDepth 24000
set_option maxHeartbeats 14800000
set_option Elab.async false
open V13.FixedPath V11 V13.Flow
variable {y : ℝ} {u : ℂ} {h H : ℝ → ℝ}

theorem half_exp : Real.exp (1/2) ≤ 2 := by
  have h : Real.exp (1/2) ^ 2 ≤ 2^2 := by
    rw [sq,←Real.exp_add,show (1:ℝ)/2+1/2=1 by norm_num]
    linarith only [Real.exp_one_lt_d9]
  exact le_of_sq_le_sq h (by norm_num)

theorem key (z : ℝ) :
    (1+|z|)*Real.exp (0.004*(|z|+101)) ≤ (5/2)*(Real.exp z+Real.exp (-z)) := by
  have ha : 1+|z| ≤ (5/4)*Real.exp (0.8*|z|) := by
    linarith only [Real.add_one_le_exp (0.8*|z|)]
  have hb : Real.exp |z| ≤ Real.exp z + Real.exp (-z) := by
    rcases le_total 0 z with hz|hz
    · rw [abs_of_nonneg hz]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    rw [abs_of_nonpos hz]
    exact le_add_of_nonneg_left (Real.exp_pos _).le
  refine le_trans (mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le) ?_
  rw [mul_assoc,←Real.exp_add]
  have hc := Real.exp_le_exp.mpr (by linarith only [abs_nonneg z] :
    0.8*|z|+0.004*(|z|+101) ≤ |z|+1/2)
  rw [Real.exp_add |z| (1/2)] at hc
  refine le_trans (mul_le_mul_of_nonneg_left
    (hc.trans (mul_le_mul hb half_exp (Real.exp_pos _).le
      (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))) (by norm_num : (0:ℝ) ≤ 5/4)) ?_
  exact le_of_eq (by ring)

def pair (r y : ℝ) := gauss (y-(r+1)) + gauss (y-(r-1))

theorem pair_eq (r y : ℝ) :
    (Real.exp (y-r)+Real.exp (-(y-r)))*gauss (y-r) = Real.exp (1/2)*pair r y := by
  rw [pair,gauss,gauss,gauss,add_mul,mul_add]
  have h₁ : Real.exp (y-r)*(unitFactor*Real.exp (-((y-r)^2/2))) =
      Real.exp (1/2)*(unitFactor*Real.exp (-((y-(r+1))^2/2))) := by
    rw [mul_left_comm,mul_left_comm (Real.exp (1/2)),←Real.exp_add,←Real.exp_add]
    ring_nf
  have h₂ : Real.exp (-(y-r))*(unitFactor*Real.exp (-((y-r)^2/2))) =
      Real.exp (1/2)*(unitFactor*Real.exp (-((y-(r-1))^2/2))) := by
    rw [mul_left_comm,mul_left_comm (Real.exp (1/2)),←Real.exp_add,←Real.exp_add]
    ring_nf
  exact congrArg₂ (· + ·) h₁ h₂

theorem pair_int (r : ℝ) : Integrable (pair r) ∧ (∫ y, pair r y) = 2 := by
  have hi (u : ℝ) : Integrable (fun y => gauss (y-u)) := by
    simp_rw [gauss_eq]
    exact integrable_gaussianPDFReal _ _
  have he (u : ℝ) : (∫ y, gauss (y-u)) = 1 := by
    simp_rw [gauss_eq]
    exact integral_gaussianPDFReal_eq_one _ one_ne_zero
  refine ⟨(hi _).add (hi _),?_⟩
  unfold pair
  rw [integral_add (hi _) (hi _),he,he]
  norm_num

theorem row_bound (hu : ‖u‖ ≤ 51) (hi : |u.im| ≤ 1.81)
    (hh : |h y| ≤ 210) (hH : |H y| ≤ columnMax y) :
    ‖rowValue true h H u y‖ ≤ 4.5e18 * pair u.re y := by
  let z := y-u.re
  have ht := (displacement_complex (z:=u) y).trans (add_le_add (le_refl _) hi)
  have he : ‖u-(h y:ℂ)‖ ≤ 261 := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs]
    linarith only [hu,hh]
  have hd : ‖testFactor true (h y) y u‖ ≤ 500*(1+|z|) := by
    rw [testFactor,if_pos rfl]
    refine (norm_add_le _ _).trans ?_
    rw [norm_one,norm_mul]
    refine le_trans (add_le_add le_rfl (mul_le_mul he ht (norm_nonneg _) (by norm_num))) ?_
    unfold z
    linarith only [abs_nonneg (y-u.re)]
  have hy : |y| ≤ |z|+51 := by
    have h' := abs_add_le (y-u.re) u.re
    rw [sub_add_cancel] at h'
    exact h'.trans (add_le_add le_rfl ((Complex.abs_re_le_norm _).trans hu))
  have hH' : |H y| ≤ 2e14*Real.exp (0.004*(|z|+101)) :=
    hH.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hy])) (by norm_num))
  have hp : 0 ≤ gauss z := (bell_positive _).le
  have hj : 0 ≤ pair u.re y := add_nonneg (bell_positive _).le (bell_positive _).le
  have h₁ := mul_le_mul_of_nonneg_right (key z) hp
  rw [mul_assoc (5/2:ℝ),show z = y-u.re from rfl,pair_eq] at h₁
  rw [rowValue,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_mul hd (mul_le_mul (source_test_phi hi y) hH' (abs_nonneg _)
    (mul_nonneg hp (by norm_num))) (by positivity) (by positivity)).trans ?_
  unfold z
  linarith only [h₁,mul_le_mul_of_nonneg_right half_exp hj]

theorem derivative_size (hu : ‖u‖ ≤ 51) (hi : |u.im| ≤ 1.81)
    (hh : ∀ y, |h y| ≤ 210) (hH : ∀ y, |H y| ≤ columnMax y) {q : ℝ} (hq : |q| ≤ 1e19) :
    ‖((0.04*q:ℝ):ℂ) - ∫ y, rowValue true h H u y‖ < 1e19 := by
  have hb := norm_integral_le_of_norm_le ((pair_int u.re).1.const_mul (4.5e18:ℝ))
    (.of_forall fun y => row_bound hu hi (hh y) (hH y))
  rw [integral_const_mul,(pair_int u.re).2] at hb
  refine (norm_sub_le _ _).trans_lt ?_
  rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<0.04)]
  linarith only [hq,hb]

end Wits.Gaussian.V14.Phase.Ellipse.Motion

end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix
open Central Parameters V13.Flow Zone MovingPanels Phase.Ellipse Phase.Ellipse.Motion
set_option maxRecDepth 31000
set_option maxHeartbeats 14500000
set_option Elab.async false
variable {n m : ℕ} {c v l : Fin n → ℝ} {a t : ℝ} {p : Parameters}
    {C : Fin (m+1) → Cell} {sel : Fin n → Fin m} {P : Panel}
    {A : Fin (m+1) → Fin n → ℝ}

def Signal (C : Fin (m+1) → Cell) (t a : ℝ) :=
  ∀ k, ∃ U : ℂ → ℂ, DifferentiableOn ℂ U (Metric.closedBall 0 3.5) ∧
    (∀ x : ℝ, U x = (val (C k) a (mapped (left (C k) t) (right (C k) t) x) : ℂ)) ∧
    ∀ r, ‖U (jouk (circle56 r))‖ ≤ 51 ∧ |(U (jouk (circle56 r))).im| ≤ 1.81

def Rates (p : Parameters) (C : Fin (m+1) → Cell)
    (sel : Fin n → Fin m) (A : Fin (m+1) → Fin n → ℝ) (l : Fin n → ℝ) (a : ℝ) :=
  (∀ y, |postAt C (dens p) a y| ≤ 210) ∧
  (∀ j k y, |rel C (dens p) a (column sel A l j) k y| ≤ Motion.columnMax y)

theorem rel_cont (hp : p.σ = 5) (r : Grid C sel c v) (ha : a ∈ Icc (0:ℝ) 1)
    (w : Direction m) (i : Fin (m+1)) :
    Continuous (rel C (dens p) a w i) := by
  have he : rel C (dens p) a w i = fun y => H (rebase C a w) (dens p) y (w.1 i) 0 := by
    funext y
    rw [numerator_eq (linked r.join a w),zero_mul,add_zero]
    rfl
  rw [he]
  exact continuous_iff_continuousAt.mpr fun y =>
    ContinuousAt.comp (g:=fun z : ℝ × ℝ => H (rebase C a w) (dens p) z.2 (w.1 i) z.1)
      (f:=fun x => ((0:ℝ),x))
      (velocity_joint (continuous_dens hp) (fun _ => gaussianPDFReal_pos _ _ _ p.Vpos)
        (rebase_order (r.ordered a ha) w) (w.1 i) y) (by fun_prop)

theorem link (p : Parameters) (C : Fin (m+1) → Cell) (a : ℝ) (w : Direction m)
    (k : Fin (m+1)) (x : ℝ) :
    slopeRate C (dens p) 0.04 a w k x =
      realG (w.1 k) (postAt C (dens p) a) (rel C (dens p) a w k) (val (C k) a x) := by
  rw [slopeRate,realG,←integral_add_left_eq_self
    (fun y => V13.Flow.D (postAt C (dens p) a y) y (val (C k) a x) *
      rel C (dens p) a w k y) (val (C k) a x)]
  rfl

theorem slope_analytic (hp : p.σ = 5) (r : Grid C sel c v) (ha : a ∈ Icc (0:ℝ) 1)
    (hA : ∀ i j, |A i j/l j| ≤ 1e19)
    (hs : Signal C t a) (hr : Rates p C sel A l a) :
    Columns C t (gcol p C sel A l a) := by
  intro j k
  let w := column sel A l j
  let h := postAt C (dens p) a
  let R := rel C (dens p) a w k
  let G := fun z => ((0.04*w.1 k:ℝ):ℂ) - ∫ y, Phase.Ellipse.rowValue true h R z y
  have hc : Continuous h := posterior_continuous (continuous_dens hp)
    (fun _ => gaussianPDFReal_pos _ _ _ p.Vpos) (r.ordered a ha)
  have hd : Continuous R := rel_cont hp r ha w k
  have hG : Differentiable ℂ G :=
    differentiable_const _ |>.sub (Motion.analytic_integral true hc hd hr.1 (hr.2 j k))
  obtain ⟨U,hU,eU,bU⟩ := hs k
  refine ⟨G ∘ U,hG.comp_differentiableOn hU,?_,?_⟩
  · intro x
    exact (derivative_size (bU x).1 (bU x).2 hr.1 (hr.2 j k) (hA k j)).le
  intro x
  let b := mapped (left (C k) t) (right (C k) t) x
  have he (y : ℝ) : Phase.Ellipse.rowValue true h R (val (C k) a b) y =
      (V13.Flow.D (h y) y (val (C k) a b) * R y:ℝ) := by
    rw [Phase.Ellipse.rowValue,testFactor,if_pos rfl,←Complex.ofReal_sub y (val (C k) a b),
      V13.FixedPath.real_phi,V13.Flow.D]
    push_cast
    ring
  rw [Function.comp_apply,eU,gcol,link]
  change G (val (C k) a b) = (realG (w.1 k) h R (val (C k) a b) : ℂ)
  simp only [G,realG,he,integral_complex_ofReal,Complex.ofReal_sub]

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix

end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix
open Central Parameters V13.Flow Zone MovingPanels Phase.Ellipse Phase.Ellipse.Motion
set_option maxRecDepth 31000
set_option maxHeartbeats 15500000
set_option Elab.async false
variable {m : ℕ} {C : Fin (m+1) → Cell} {t a θ : ℝ}

def coordinate (c : Cell) (x : ℝ) := 2*(x-c.l)/(c.r-c.l)-1

def Charted (c : Cell) :=
  ∃ (b : Axis) (P : Outer.Polynomial) (s : ℝ),
    0 < b.d ∧ 1 ≤ b.value ∧ |s| ≤ b.value ∧ Poly.tested b P = true ∧
    (∀ x, c.u x = Outer.trial P s (coordinate c x))

structure FullEnvelope (C : Fin (m+1) → Cell) : Prop where
  width : Trial.Widths C
  charts : ∀ i, Charted (C i)
  shift : ∀ i, |(C i).q| ≤ 0.32

theorem FullEnvelope.travel (e : FullEnvelope C) (ha : a ∈ Icc (0:ℝ) 1) (i : Fin (m+1)) :
    |a*(C i).q| ≤ 0.32 := by
  rw [abs_mul,abs_of_nonneg ha.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) ha.2).trans (e.shift i)

theorem FullEnvelope.source (e : FullEnvelope C) (ht : t ∈ Icc (0:ℝ) 1) (ha : a ∈ Icc (0:ℝ) 1) :
    Signal C t a := by
  intro i
  obtain ⟨b,P,s,hd,hv,hs,hc,he⟩ := e.charts i
  let c := C i
  let Z := fun z => Phase.Ellipse.back c.l c.r (affine (left c t) (right c t) z)
  let U := fun z => Poly.eval (Z z) s 0 P + ((a*c.q:ℝ):ℂ)
  refine ⟨U,?_,?_,?_⟩
  · have hz : Differentiable ℂ Z := by
      unfold Z Phase.Ellipse.back affine
      simp only [div_eq_mul_inv]
      fun_prop
    exact (((Poly.diff s 0 P).comp hz).add (differentiable_const _)).differentiableOn
  · intro x
    have hz : Z x = ((coordinate c (mapped (left c t) (right c t) x):ℝ):ℂ) := by
      unfold Z coordinate mapped span Phase.Ellipse.back affine
      push_cast
      ring
    unfold U
    rw [hz,
      Poly.exact_real,val,he,Complex.ofReal_add]
    rfl
  intro r
  have hz : ‖Z (jouk (circle56 r))‖ ≤ 3.5 := by
    obtain ⟨_,hl,hu,hw⟩ := e.width i
    rcases hl with h | ⟨h,vl,vr⟩
    · exact (Motion.back_radius h (Trial.motion hu ht) (Trial.motion hw ht) r).le
    unfold Z c left right cut
    rw [vl,vr,mul_zero,add_zero,add_zero]
    exact (Motion.back_fixed h r).le
  obtain ⟨h₁,h₂⟩ := Poly.checked hd hv hs hz hc
  unfold U
  constructor
  · refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs]
    have ht' : |a*c.q| ≤ 0.32 := e.travel ha i
    linarith only [ht',h₁]
  rw [Complex.add_im,Complex.ofReal_im,add_zero]
  exact h₂.le

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix

end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.FullEnvelope
open Central Parameters V13.Flow Zone
set_option maxRecDepth 26000
set_option maxHeartbeats 8500000
set_option Elab.async false
variable {m : ℕ} {C : Fin (m+1) → Cell} {a x y : ℝ} {p : Parameters} {i : Fin (m+1)}

theorem distance (e : FullEnvelope C) (i : Fin (m+1)) :
    3.5 < (C i).r - (C i).l := by
  rcases (e.width i).2.1 with h|h
  · exact lt_trans (by norm_num) h
  exact h.1

theorem width_lower (e : FullEnvelope C) (ha : a ∈ Icc (0:ℝ) 1) (i : Fin (m+1)) :
    2.6 < right (C i) a - left (C i) a := by
  obtain ⟨_,_,hu,hv⟩ := e.width i
  unfold left right cut
  linarith only [e.distance i,(abs_le.mp (Trial.motion hu ha)).2,(abs_le.mp (Trial.motion hv ha)).1]

theorem argument (e : FullEnvelope C) (ha : a ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc (left (C i) a) (right (C i) a)) :
    |coordinate (C i) x| ≤ 1.3 := by
  obtain ⟨_,_,hu,hv⟩ := e.width i
  have h := e.distance i
  have hd : 0 < (C i).r - (C i).l := by linarith only [h]
  rw [coordinate,abs_le,le_sub_iff_add_le,le_div_iff₀ hd,sub_le_iff_le_add,div_le_iff₀ hd]
  unfold left right cut at hx
  constructor
  · linarith only [hx.1,h,(abs_le.mp (Trial.motion hu ha)).1]
  linarith only [hx.2,h,(abs_le.mp (Trial.motion hv ha)).2]

theorem value (e : FullEnvelope C) (ha : a ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc (left (C i) a) (right (C i) a)) :
    |val (C i) a x| ≤ 50 := by
  obtain ⟨b,P,s,hd,hv,hs,hc,he⟩ := e.charts i
  have hz : ‖(coordinate (C i) x:ℂ)‖ ≤ 3.5 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (e.argument ha hx).trans (by norm_num)
  have hh := (Poly.checked hd hv hs hz hc).1
  rw [Poly.exact_real,Complex.norm_real,Real.norm_eq_abs] at hh
  rw [val,he,Outer.trial]
  exact (abs_add_le _ _).trans ((add_le_add hh.le (e.travel ha i)).trans (by norm_num))

theorem variation (e : FullEnvelope C) (ha : a ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc (left (C i) a) (right (C i) a))
    (hy : y ∈ Icc (left (C i) a) (right (C i) a)) (hxy : |x-y| ≤ 0.01) :
    |val (C i) a x - val (C i) a y| ≤ 0.002 := by
  obtain ⟨b,P,s,hd,hv,hs,hc,he⟩ := e.charts i
  have h := e.distance i
  have hp : 0 < (C i).r - (C i).l := by linarith only [h]
  have hu : |coordinate (C i) x - coordinate (C i) y| ≤ 0.006 := by
    rw [coordinate,coordinate,sub_sub_sub_cancel_right,←sub_div,←mul_sub,
      sub_sub_sub_cancel_right,abs_div,abs_mul,abs_of_pos hp,
      abs_of_pos (by norm_num : (0:ℝ)<2),div_le_iff₀ hp]
    linarith only [h,hxy]
  rw [val,val,add_sub_add_right_eq_sub,he,he]
  refine (Poly.close hd hv hs (e.argument ha hx) (e.argument ha hy) hc).trans ?_
  linarith only [hu]

theorem window (e : FullEnvelope C) (hp : p.σ = 5) (ha : a ∈ Icc (0:ℝ) 1) :
    V13.Flow.Window C (dens p) 67 a := by
  refine ⟨by norm_num,fun i => (e.width.moved ha i).1,?_⟩
  intro i x hx
  have hc : |dens p x| ≤ 0.08 := by
    rw [abs_of_pos (show 0 < dens p x from gaussianPDFReal_pos _ _ _ p.Vpos),dens_eq hp]
    refine (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)).trans ?_
    · linarith only [sq_nonneg x]
    linarith only [Gap.Lift.normal_high]
  obtain ⟨_,_,hl,hr⟩ := e.width i
  obtain ⟨hu,hw⟩ := e.width.moved ha i
  rw [sizeAt,abs_of_pos (sub_pos.mpr hu)]
  linarith only [e.shift i,hl,hr,hw,e.value ha hx,hc]

theorem posterior (e : FullEnvelope C) (hp : p.σ = 5) (ha : a ∈ Icc (0:ℝ) 1) (y : ℝ) :
    |postAt C (dens p) a y| ≤ 67 :=
  receiver_bound (continuous_dens hp) (fun _ => gaussianPDFReal_pos _ _ _ p.Vpos)
    (e.window hp ha) y

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.FullEnvelope

end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.FullEnvelope
open Central Parameters V13.Flow V11 Zone
set_option maxRecDepth 26000
set_option maxHeartbeats 9500000
set_option Elab.async false
variable {m n : ℕ} {C : Fin (m+1) → Cell} {a x u t z L : ℝ} {p : Parameters} {i : Fin (m+1)}
    {sel : Fin n → Fin m} {c v : Fin n → ℝ}

def growth (y : ℝ) := Real.exp (0.004*(|y|+50))

theorem growth_pos (y : ℝ) : 0 < growth y := Real.exp_pos _

theorem ratio_bell (hu : |u| ≤ 50) (ht : |t| ≤ 50) (hd : |u-t| ≤ 0.002) (y : ℝ) :
    gauss (y-u) ≤ growth y * gauss (y-t) := by
  have hs : |y-(u+t)/2| ≤ |y|+50 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [abs_add_le u t,hu,ht]
  have he : (u-t)*(y-(u+t)/2) ≤ 0.002*(|y|+50) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul hd hs (abs_nonneg _) (by norm_num)
  rw [gauss,gauss,growth,mul_left_comm (Real.exp _),←Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by linarith only [he,abs_nonneg y])) norm_pos.le

theorem radius (r : Grid C sel c v) (b : Partition L C (edges C)) (hL : L ≤ 50)
    (ha : a ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (left (C i) a) (right (C i) a)) :
    |x| ≤ 50 := by
  have h := ascending r b ha
  rw [abs_le]
  constructor
  · refine (neg_le_neg hL).trans (le_trans ?_ hx.1)
    rw [←b.start a,←b.left]
    exact h (Fin.zero_le _)
  refine hx.2.trans (le_trans ?_ hL)
  rw [←b.stop a,←b.right]
  exact h (Fin.le_last _)

theorem source_id (hp : p.σ = 5) (x : ℝ) :
    dens p x = V13.FixedPath.sourcePdf x := by
  rw [dens_eq hp,neg_div]
  rfl

theorem point (e : FullEnvelope C) (hp : p.σ = 5) (r : Grid C sel c v)
    (b : Partition L C (edges C)) (hL : L ≤ 50) (ha : a ∈ Icc (0:ℝ) 1)
    (hz : z ∈ Icc (left (C i) a) (right (C i) a))
    (hx : x ∈ Icc (left (C i) a) (right (C i) a)) (hd : |x-z| ≤ 0.01) (y : ℝ) :
    V13.Flow.density (C i) (dens p) y 0 a z ≤
      1.25*growth y * V13.Flow.density (C i) (dens p) y 0 a x := by
  have hs : dens p z ≤ 1.25 * dens p x := by
    rw [source_id hp,source_id hp]
    linarith only [Phase.Ellipse.peak_floor (radius r b hL ha hz)
      (radius r b hL ha hx) (hd.trans (by norm_num))]
  have hu := ratio_bell (e.value ha hz) (e.value ha hx)
    (e.variation ha hz hx ((abs_sub_comm _ _).trans_le hd)) y
  simp only [V13.Flow.density,zed,mul_zero,add_zero]
  have h₁ : 0 < gauss (y-val (C i) a z) := mul_pos norm_pos (Real.exp_pos _)
  exact (mul_le_mul hu hs (gaussianPDFReal_pos _ _ _ p.Vpos).le (h₁.le.trans hu)).trans_eq
    (by ring)

theorem positive (e : FullEnvelope C) (_hp : p.σ = 5) (ha : a ∈ Icc (0:ℝ) 1)
    (i : Fin (m+1)) (y : ℝ) : 0 ≤ slab (C i) (V13.Flow.density (C i) (dens p) y 0) a := by
  apply intervalIntegral.integral_nonneg (e.width.moved ha i).1.le
  exact fun x _ => (mul_pos (mul_pos norm_pos (Real.exp_pos _))
    (gaussianPDFReal_pos _ _ _ p.Vpos)).le

theorem terminal (e : FullEnvelope C) (hp : p.σ = 5) (r : Grid C sel c v)
    (b : Partition L C (edges C)) (hL : L ≤ 50) (ha : a ∈ Icc (0:ℝ) 1)
    (hz : z = left (C i) a ∨ z = right (C i) a) (y : ℝ) :
    V13.Flow.density (C i) (dens p) y 0 a z ≤
      125*growth y * V13.Flow.total C (dens p) y 0 a := by
  obtain ⟨hz',l,h₁,h₂,h₃⟩ := Phase.Ellipse.edge_slice
    (le_trans (by norm_num) (e.width_lower ha i).le) hz
  let f := V13.Flow.density (C i) (dens p) y 0 a
  have hf : Continuous f := continuous_slice (density_cont _ (continuous_dens hp) _ _) _
  have hpos (x) : 0 ≤ f x := (mul_pos (mul_pos norm_pos (Real.exp_pos _))
    (gaussianPDFReal_pos _ _ _ p.Vpos)).le
  have h₀ : l ≤ l+0.01 := by linarith
  have hr : ∀ x ∈ Icc l (l+0.01), f z ≤ 1.25*growth y*f x := by
    intro x hx
    exact e.point hp r b hL ha hz' ⟨h₁.trans hx.1,hx.2.trans h₂⟩ (h₃ x hx) y
  have ht := intervalIntegral.integral_mono_on (μ:=volume) h₀
    (f:=fun _ => f z) (g:=fun x => 1.25*growth y*f x)
    (continuous_const.intervalIntegrable _ _) ((continuous_const.mul hf).intervalIntegrable _ _) hr
  rw [intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul] at ht
  have he := intervalIntegral.integral_mono_interval h₁ h₀ h₂
    (show 0 ≤ᵐ[volume.restrict (Ioc (left (C i) a) (right (C i) a))] f from
      Filter.Eventually.of_forall hpos)
    (hf.intervalIntegrable _ _)
  have hs : slab (C i) (V13.Flow.density (C i) (dens p) y 0) a ≤ V13.Flow.total C (dens p) y 0 a :=
    Finset.single_le_sum (f:=fun k => slab (C k) (V13.Flow.density (C k) (dens p) y 0) a)
      (fun k _ => e.positive hp ha k y) (Finset.mem_univ i)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (mul_nonneg (by norm_num) (growth_pos y).le))
  change f z ≤ 125*growth y * ∫ x in left (C i) a..right (C i) a, f x
  linarith only [ht,mul_le_mul_of_nonneg_left he (growth_pos y).le]

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.FullEnvelope

end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.FullEnvelope
open Central Parameters V13.Flow V11 Zone
set_option maxRecDepth 30000
set_option maxHeartbeats 10500000
set_option Elab.async false
variable {m n : ℕ} {C : Fin (m+1) → Cell} {a x z L : ℝ} {p : Parameters} {i : Fin (m+1)}
    {sel : Fin n → Fin m} {c v l : Fin n → ℝ} {A : Fin (m+1) → Fin n → ℝ}

theorem positive_total (e : FullEnvelope C) (hp : p.σ = 5) (ha : a ∈ Icc (0:ℝ) 1)
    (y : ℝ) : 0 < V13.Flow.total C (dens p) y 0 a :=
  strictly_positive C (continuous_dens hp) (fun _ => gaussianPDFReal_pos _ _ _ p.Vpos)
    y 0 a (fun k => (e.width.moved ha k).1)

theorem centred (e : FullEnvelope C) (hp : p.σ = 5) (ha : a ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc (left (C i) a) (right (C i) a)) (y : ℝ) :
    |val (C i) a x - postAt C (dens p) a y| ≤ 120 :=
  (abs_sub _ _).trans ((add_le_add (e.value ha hx) (e.posterior hp ha y)).trans (by norm_num))

theorem one_side (e : FullEnvelope C) (hp : p.σ = 5) (r : Grid C sel c v)
    (b : Partition L C (edges C)) (hL : L ≤ 50) (ha : a ∈ Icc (0:ℝ) 1)
    (hz : z = left (C i) a ∨ z = right (C i) a) (y : ℝ) :
    |dens p z * V13.Flow.E (postAt C (dens p) a y) y (val (C i) a z)| ≤
      15000*growth y*V13.Flow.total C (dens p) y 0 a := by
  have hz' : z ∈ Icc (left (C i) a) (right (C i) a) := by
    rcases hz with h|h
    · exact h.symm ▸ left_mem_Icc.mpr (r.ordered a ha i).le
    exact h.symm ▸ right_mem_Icc.mpr (r.ordered a ha i).le
  have ht := e.terminal hp r b hL ha hz y
  simp only [V13.Flow.density,zed,mul_zero,add_zero] at ht
  have h₁ : 0 < gauss (y-val (C i) a z) := mul_pos norm_pos (Real.exp_pos _)
  have h₂ : 0 < dens p z := gaussianPDFReal_pos _ _ _ p.Vpos
  rw [V13.Flow.E,mul_comm (dens p z),mul_assoc,abs_mul,abs_of_pos (mul_pos h₁ h₂)]
  exact (mul_le_mul (e.centred hp ha hz' y) ht (mul_pos h₁ h₂).le
    (by norm_num)).trans_eq (by ring)

theorem boundary (e : FullEnvelope C) (hp : p.σ = 5) (r : Grid C sel c v)
    (b : Partition L C (edges C)) (hL : L ≤ 50) (ha : a ∈ Icc (0:ℝ) 1)
    (k : Fin m) (y : ℝ) :
    |dens p (left (C k.succ) a)*jumpE C y (postAt C (dens p) a y) a k| ≤
      30000*growth y*V13.Flow.total C (dens p) y 0 a := by
  have h₁ := e.one_side hp r b hL ha (i:=k.castSucc)
    (Or.inr (common_cut r.join k a).symm) y
  have h₂ := e.one_side hp r b hL ha (i:=k.succ) (Or.inl rfl) y
  unfold jumpE
  rw [mul_sub]
  exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

theorem flux (e : FullEnvelope C) (hp : p.σ = 5) (r : Grid C sel c v)
    (b : Partition L C (edges C)) (hL : L ≤ 50) (ha : a ∈ Icc (0:ℝ) 1)
    (A : Fin (m+1) → Fin n → ℝ) (hl : ∀ j, 1e-8 ≤ l j) (j : Fin n) (y : ℝ) :
    |∑ k : Fin m, (column sel A l j).2 k * dens p (left (C k.succ) a) *
      jumpE C y (postAt C (dens p) a y) a k| ≤
      3.3e12*growth y*V13.Flow.total C (dens p) y 0 a := by
  rw [Finset.sum_eq_single_of_mem (sel j) (Finset.mem_univ _)]
  · simp only [column,if_pos rfl]
    rw [mul_assoc,abs_mul]
    exact (mul_le_mul (Zone.scalar (hl j) (x:=1) (by norm_num))
      (e.boundary hp r b hL ha (sel j) y) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  intro k _ hk
  simp only [column,if_neg (Ne.symm hk),zero_mul]

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.FullEnvelope

end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.FullEnvelope
open Central Parameters V13.Flow V11 Zone
set_option maxRecDepth 30000
set_option maxHeartbeats 10500000
set_option Elab.async false
variable {m n : ℕ} {C : Fin (m+1) → Cell} {a x L : ℝ} {p : Parameters} {i : Fin (m+1)}
    {sel : Fin n → Fin m} {c v l : Fin n → ℝ} {A : Fin (m+1) → Fin n → ℝ}

theorem term (e : FullEnvelope C) (hp : p.σ = 5) (ha : a ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc (left (C i) a) (right (C i) a)) (y : ℝ) :
    |1+(val (C i) a x - postAt C (dens p) a y)*(y-val (C i) a x)| ≤ 30000*growth y := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_one,abs_mul]
  have h := mul_le_mul (e.centred hp ha hx y)
    ((abs_sub y _).trans (add_le_add le_rfl (e.value ha hx))) (abs_nonneg _) (by norm_num)
  unfold growth
  linarith only [h,Real.add_one_le_exp (0.004*(|y|+50))]

theorem interior (e : FullEnvelope C) (hp : p.σ = 5) (ha : a ∈ Icc (0:ℝ) 1)
    (i : Fin (m+1)) (y : ℝ) :
    |∫ x in left (C i) a..right (C i) a,
        V13.Flow.D (postAt C (dens p) a y) y (val (C i) a x)*dens p x| ≤
      30000*growth y*slab (C i) (V13.Flow.density (C i) (dens p) y 0) a := by
  let f := fun x => V13.Flow.D (postAt C (dens p) a y) y (val (C i) a x)*dens p x
  have hl := (e.width.moved ha i).1.le
  have hc : Continuous f := by
    have hu := (C i).hu
    have hf := continuous_dens hp
    unfold f V13.Flow.D gauss val
    fun_prop
  have hd := continuous_slice (density_cont (C i) (continuous_dens hp) y 0) a
  rw [slab,←intervalIntegral.integral_const_mul]
  have he : (∫ x in left (C i) a..right (C i) a, ‖f x‖) ≤ ∫ x in
      left (C i) a..right (C i) a,
        30000*growth y*V13.Flow.density (C i) (dens p) y 0 a x := by
    apply intervalIntegral.integral_mono_on hl (hc.norm.intervalIntegrable _ _)
      ((continuous_const.fun_mul hd).intervalIntegrable _ _)
    intro x hx
    have hn : 0 < V13.Flow.density (C i) (dens p) y 0 a x :=
      mul_pos (mul_pos norm_pos (Real.exp_pos _)) (gaussianPDFReal_pos _ _ _ p.Vpos)
    simp only [V13.Flow.density,zed,mul_zero,add_zero] at hn ⊢
    unfold f V13.Flow.D
    rw [Real.norm_eq_abs,mul_assoc,abs_mul,abs_of_pos hn]
    exact mul_le_mul_of_nonneg_right (e.term hp ha hx y) hn.le
  refine le_trans ?_ he
  rw [intervalIntegral.integral_of_le hl,intervalIntegral.integral_of_le hl,←Real.norm_eq_abs]
  exact norm_integral_le_integral_norm _

theorem bulk (e : FullEnvelope C) (hp : p.σ = 5) (ha : a ∈ Icc (0:ℝ) 1)
    (sel : Fin n → Fin m) (hl : ∀ j, 1e-8 ≤ l j) (hA : ∀ i j, |A i j| ≤ 1.1)
    (j : Fin n) (k : Fin (m+1)) (y : ℝ) :
    |∑ i, ((column sel A l j).1 i-(column sel A l j).1 k)*
      (∫ x in left (C i) a..right (C i) a,
        V13.Flow.D (postAt C (dens p) a y) y (val (C i) a x)*dens p x)| ≤
      6.6e12*growth y*V13.Flow.total C (dens p) y 0 a := by
  rw [V13.Flow.total,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  have hu := (abs_sub _ _).trans
    (add_le_add (Zone.scalar (hl j) (hA i j)) (Zone.scalar (hl j) (hA k j)))
  rw [abs_mul]
  exact (mul_le_mul hu (e.interior hp ha i y) (abs_nonneg _) (by norm_num)).trans_eq (by ring)

theorem rates (e : FullEnvelope C) (hp : p.σ = 5) (r : Grid C sel c v)
    (b : Partition L C (edges C)) (hL : L ≤ 50) (ha : a ∈ Icc (0:ℝ) 1)
    (hl : ∀ j, 1e-8 ≤ l j) (hA : ∀ i j, |A i j| ≤ 1.1) :
    Rates p C sel A l a := by
  refine ⟨fun y => (e.posterior hp ha y).trans (by norm_num),?_⟩
  intro j k y
  have ht := e.positive_total hp ha y
  rw [rel_eq,abs_div,abs_of_pos ht,div_le_iff₀ ht]
  refine (abs_add_le _ _).trans ((add_le_add (e.bulk hp ha sel hl hA j k y)
    (e.flux hp r b hL ha A hl j y)).trans ?_)
  change _ ≤ 2e14*growth y*V13.Flow.total C (dens p) y 0 a
  linarith only [mul_pos (growth_pos y) ht]

theorem analytic (e : FullEnvelope C) (hp : p.σ = 5) (r : Grid C sel c v)
    (b : Partition L C (edges C)) (hL : L ≤ 50) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (ha : a ∈ Icc (0:ℝ) 1)
    (hl : ∀ j, 1e-8 ≤ l j) (hA : ∀ i j, |A i j| ≤ 1.1) :
    Columns C t (gcol p C sel A l a) :=
  slope_analytic hp r ha (fun i j => (Zone.scalar (hl j) (hA i j)).trans (by norm_num))
    (e.source ht ha) (e.rates hp r b hL ha hl hA)

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.FullEnvelope

end
end
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell
open Central Parameters Rows Rows.Thirteen Local13 MovingPanels
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 34000
set_option Elab.async false
variable {p : Parameters} {θ t a : ℝ} {c : Cut → ℝ}

def shiftBudget (i : Cell) : ℕ := ∑ j, (Lift.matrix i j).natAbs*Lift.cap j
theorem check_shift_budget : ∀ i, shiftBudget i ≤ 32*2^105 := by decide +kernel

theorem physical_shift (hc : Moved c (refcut θ)) (i : Cell) :
    |(state θ c i).q| ≤ 0.32 := by
  change |Lift.shift (diffcut c θ) i| ≤ _
  have hv (j : Fin 11) : |diffcut c θ j| ≤ (Lift.cap j:ℝ)/100 := by
    refine (hc.2.2 (free j)).trans ?_
    rw [Rows.coord,Rows.Thirteen.shift_cap]
    push_cast
    exact le_of_eq (by ring)
  unfold Lift.shift
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  refine le_trans (b:=(shiftBudget i:ℝ)/(100*2^105)) ?_ ?_
  · rw [shiftBudget,Nat.cast_sum,Finset.sum_div]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [abs_div,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^105),
      Nat.cast_mul,Nat.cast_natAbs,Int.cast_abs]
    have hi := mul_le_mul_of_nonneg_left (hv j) (abs_nonneg (Lift.matrix i j:ℝ))
    exact (div_le_div_of_nonneg_right hi (by positivity : (0:ℝ) ≤ 2^105)).trans_eq (by ring)
  have he : (shiftBudget i:ℝ) ≤ 32*2^105 := by exact_mod_cast check_shift_budget i
  rw [div_le_iff₀ (by positivity)]
  linarith only [he]

theorem physical_envelope (ht : |θ-phase| ≤ 0.003) (hc : Moved c (refcut θ)) :
    Moving.Matrix.FullEnvelope (state θ c) := by
  have hh : |argument θ| ≤ phaseB.value :=
    (small_argument ht).trans (by norm_num [phaseB,Axis.value])
  exact ⟨physical_widths ht hc,fun i =>
    ⟨phaseB,Local13.cells i,argument θ,by decide,by norm_num [phaseB,Axis.value],
      hh,Moving.Poly.central i,fun _ => rfl⟩,physical_shift hc⟩

theorem physical_raw (i : Cell) (j : Fin 11) :
    |Moving.Zone.qentry panel_local_0 i j| ≤ 1.1 := by
  have chk : ∀ a : Cell, ∀ b : Fin 11,
      10*|Moving.Zone.component panel_local_0 a.val b.val| ≤ 11*MovingPanels.D := by
    decide +kernel
  rw [Moving.Zone.qentry,abs_div,abs_of_pos D_positive,div_le_iff₀ D_positive]
  have e := (Int.cast_le (R:=ℝ)).mpr (chk i j)
  push_cast at e
  linarith only [e]

theorem physical_analytic (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.00026)
    (hc : Moved c (refcut θ)) (ht : t ∈ Icc (0:ℝ) 1) (ha : a ∈ Icc (0:ℝ) 1) :
    Moving.Matrix.Columns (state θ c) t
      (Moving.Matrix.gcol p (state θ c) Moving.longSel (Moving.Zone.qentry panel_local_0) lam a) := by
  have e := physical_envelope (hθ.trans (by norm_num)) hc
  have r := physical_grid hθ hc
  have H := actual_ends (argument θ)
  exact e.analytic hp r (Moving.partition (L:=49.4) r H.1 H.2)
    (by norm_num) ht ha Moving.Zone.local_minimum physical_raw

open Moving Moving.Matrix

def observedSamples (p : Parameters) (θ : ℝ) (c : Cut → ℝ) (t a : ℝ) :=
  let A : Fin 13 → Fin 11 → ℝ := Zone.qentry panel_local_0
  let C := state θ c
  let g := gcol p C longSel A lam a
  ∃ (S : Samples 11 (13*48)) (R : Fin 11 → Fin 11 → ℝ),
    S.lift = samples C t (qcol A lam) ∧
    Fits S (Moving.Matrix.mass p C t) (samples C t g) ∧
    Moving.Matrix.Cuts (Moving.Matrix.boundary p C longSel A lam t a) R ∧ Recorded panel_local_0 S R

def ObservedSamples (p : Parameters) (θ : ℝ) (c : Cut → ℝ) : Prop :=
  (∀ t ∈ Ioo (0:ℝ) 1, ∀ a ∈ Ioo (0:ℝ) t, observedSamples p θ c t a) ∧
  (∀ a ∈ Icc (0:ℝ) 1, observedSamples p θ c 1 a)

theorem physical_evaluation_of_samples (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.00026)
    (hc : Moved c (refcut θ)) (h : ObservedSamples p θ c) : PhysicalEvaluation p θ c :=
  ⟨fun _ ht _ ha => ⟨physical_analytic hp hθ hc (Ioo_subset_Icc_self ht)
    ⟨ha.1.le,(ha.2.trans ht.2).le⟩,h.1 _ ht _ ha⟩,
    fun _ ha => ⟨physical_analytic hp hθ hc (by norm_num) ha,h.2 _ ha⟩⟩

end Wits.Gaussian.V14.Outer.Debit.Common.Shell
end

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell
open Central Parameters Rows Rows.Thirteen Local13 MovingPanels
open Moving Moving.Matrix
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 34000
set_option Elab.async false
variable {p : Parameters} {θ t a : ℝ} {c : Cut → ℝ}

def sumPanel (p : Parameters) (θ : ℝ) (c : Cut → ℝ) (t a : ℝ) (i j : Fin 11) :=
  let A : Fin 13 → Fin 11 → ℝ := Zone.qentry panel_local_0
  let C := state θ c
  let g := gcol p C longSel A lam a
  mixedSum (Moving.Matrix.mass p C t) (samples C t (qcol A lam)) (samples C t g) i j +
    Moving.Matrix.boundary p C longSel A lam t a i j

def sumGram (p : Parameters) (θ : ℝ) (c : Cut → ℝ) (a : ℝ) (i j : Fin 11) :=
  let A : Fin 13 → Fin 11 → ℝ := Zone.qentry panel_local_0
  let C := state θ c
  let g := gcol p C longSel A lam a
  mixedSum (Moving.Matrix.mass p C 1) (samples C 1 g) (samples C 1 g) i j

def radLocal (i j : Fin 11) := (MovingPanels.rad panel_local_0 i.val j.val:ℝ)/MovingPanels.D
def gramLocal (i j : Fin 11) := (MovingPanels.gram panel_local_0 i.val j.val:ℝ)/MovingPanels.D

/-- The 121 signed bulk-and-boundary entries on the open triangle and the
    66 distinct Gram entries on the terminal interval. -/
structure SignedRows (p : Parameters) (θ : ℝ) (c : Cut → ℝ) : Prop where
  panel : ∀ t ∈ Ioo (0:ℝ) 1, ∀ a ∈ Ioo (0:ℝ) t, ∀ i j : Fin 11,
    Moving.Matrix.center panel_local_0 i j - radLocal i j ≤ sumPanel p θ c t a i j ∧
    (i ≠ j → sumPanel p θ c t a i j ≤ Moving.Matrix.center panel_local_0 i j + radLocal i j)
  gram : ∀ a ∈ Icc (0:ℝ) 1, ∀ i j : Fin 11, i ≤ j →
    |sumGram p θ c a i j| ≤ min (gramLocal i j) (gramLocal j i)

theorem sumGram_swap (p : Parameters) (θ : ℝ) (c : Cut → ℝ) (a : ℝ) (i j : Fin 11) :
    sumGram p θ c a i j = sumGram p θ c a j i := by
  unfold sumGram mixedSum
  exact Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

theorem signed_entries (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.00026)
    (hc : Moved c (refcut θ)) (h : SignedRows p θ c) : PhysicalEntries p θ c := by
  let A : Fin 13 → Fin 11 → ℝ := Zone.qentry panel_local_0
  let C := state θ c
  have hw := physical_widths (hθ.trans (by norm_num)) hc
  constructor
  · intro t ht a ha i j
    have ht' := Ioo_subset_Icc_self ht
    have ha' : a ∈ Icc (0:ℝ) 1 := ⟨ha.1.le,(ha.2.trans ht.2).le⟩
    have hg := physical_analytic hp hθ hc ht' ha'
    have hq : Columns C t (qcol A lam) := fun r k => constant_column _ _ (physical_coefficients k r)
    have he : |mixed p C longSel A lam t a i j - sumPanel p θ c t a i j| ≤ 1e-25 := by
      unfold mixed sumPanel
      rw [add_sub_add_right_eq_sub]
      exact pair_rule (by decide) (fun k => (hw.moved ht' k).1) (from_columns hp hw ht' hq hg) i j
    obtain ⟨hl,hu⟩ := h.panel t ht a ha i j
    change Moving.Matrix.center panel_local_0 i j - (radLocal i j+1e-25) ≤
      mixed p C longSel A lam t a i j ∧
      (i ≠ j → mixed p C longSel A lam t a i j ≤
        Moving.Matrix.center panel_local_0 i j + (radLocal i j+1e-25))
    constructor
    · linarith only [hl,(abs_le.mp he).1]
    intro hn
    linarith only [hu hn,(abs_le.mp he).2]
  intro a ha i j
  have ht : (1:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
  have hg := physical_analytic hp hθ hc ht ha
  have he : |squares p C longSel A lam 1 a i j - sumGram p θ c a i j| ≤ 1e-25 :=
    pair_rule (by decide) (fun k => (hw.moved ht k).1) (from_columns hp hw ht hg hg) i j
  have hb : |sumGram p θ c a i j| ≤ gramLocal i j := by
    rcases le_total i j with hij|hji
    · exact (h.gram a ha i j hij).trans (min_le_left _ _)
    rw [sumGram_swap]
    exact (h.gram a ha j i hji).trans (min_le_right _ _)
  change |squares p C longSel A lam 1 a i j| ≤ gramLocal i j+1e-25
  linarith only [hb,(abs_sub_abs_le_abs_sub _ _).trans he]

end Wits.Gaussian.V14.Outer.Debit.Common.Shell
end
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps
open Parameters Reference ClassicalBounds ClassicalBounds.Strips Trace
open Reach Remote MatrixProof Joint Outer.Debit ClosedGrid Outer.Rows.Thirteen
open Joint.Transfer23 InlineTransfer Rebase
open V13.FixedPath SplitTotals
open InnerPaper.Near Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Phase.Hessian Phase.Hessian.Tight
set_option maxRecDepth 36000
set_option maxHeartbeats 11000000
set_option autoImplicit false
set_option Elab.async false
open V13.FixedPath.WideSample
end Wits.Gaussian.V14.Inward.Jumps
end

