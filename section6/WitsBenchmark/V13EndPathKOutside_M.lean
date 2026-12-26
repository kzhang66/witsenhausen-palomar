/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V13EndPathKCheb

@[expose] public section

/-! ### V13EndPathKOutside -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow


theorem phase_move {s : ℝ} (hs : |s| ≤ 1) (n : ℕ) :
    |cheb n s-cheb n 0| ≤ 2*n*|s| := by
  induction n using Nat.twoStepInduction with
  | zero => simp [cheb]
  | one => simp only [cheb,sub_zero,Nat.cast_one];linarith [abs_nonneg s]
  | more n ih _ =>
    rw [recur,recur,mul_zero,zero_mul,zero_sub,sub_neg_eq_add,
      show 2*s*cheb (n+1) s-cheb n s+cheb n 0 = 2*s*cheb (n+1) s-(cheb n s-cheb n 0) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    push_cast
    have he := mul_le_mul_of_nonneg_left (cheb_bounded (n+1) hs)
      (by positivity : 0 ≤ 2*|s|)
    linarith [abs_nonneg s]

theorem small_extension {x : ℝ} (hl : 1 ≤ x) (hu : x ≤ 1.001) (n : ℕ) (hn : n ≤ 10) :
    |cheb n x| ≤ 1+0.0012*(n:ℝ)^2 ∧
    |cheb (n+1) x-cheb n x| ≤ 0.0012*(2*(n:ℝ)+1) := by
  induction n with
  | zero =>
    simp only [cheb,abs_one,Nat.cast_zero]
    rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    constructor <;> linarith
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := ih (by omega)
    have h₃ : |cheb (n+1) x| ≤ 1+0.0012*((n:ℝ)+1)^2 := by
      linarith only [(abs_sub_abs_le_abs_sub (cheb (n+1) x) (cheb n x)),h₁,h₂]
    have he : |cheb (n+1) x| ≤ 1.2 := by
      have ht : (n:ℝ)+1 ≤ 10 := by exact_mod_cast hn
      nlinarith [(show (0:ℝ) ≤ n by positivity)]
    rw [Nat.cast_succ]
    refine ⟨h₃,?_⟩
    rw [recur,show 2*x*cheb (n+1) x-cheb n x-cheb (n+1) x =
      2*(x-1)*cheb (n+1) x+(cheb (n+1) x-cheb n x) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ 2*(x-1))]
    nlinarith

theorem extended_range {x : ℝ} (hx : |x| ≤ 1.001) (n : ℕ) (hn : n ≤ 10) :
    |cheb n x| ≤ 1.2 := by
  rcases le_total |x| 1 with hi|hi
  · exact (cheb_bounded _ hi).trans (by norm_num)
  have hh := (small_extension hi hx n hn).1
  have he : |cheb n (|x|)| = |cheb n x| := by
    rcases le_total 0 x with hs|hs
    · rw [abs_of_nonneg hs]
    · rw [abs_of_nonpos hs,cheb_mirror,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  rw [he] at hh
  nlinarith [(show (n:ℝ) ≤ 10 by exact_mod_cast hn), (show 0 ≤ (n:ℝ) by positivity)]

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V14PhaseChebyshev -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

namespace Ellipse

def T : ℕ → ℂ → ℂ
  | 0, _ => 1
  | 1, z => z
  | n+2, z => 2*z*T (n+1) z-T n z

theorem realT (n : ℕ) (x : ℝ) : T n x = (cheb n x:ℂ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [T,cheb]
  | one => simp [T,cheb]
  | more n h₁ h₂ =>
    rw [T,recur,h₁,h₂]
    push_cast
    rfl

def jouk (w : ℂ) := (w+w⁻¹)/2

theorem liftT (n : ℕ) {w : ℂ} (hw : w ≠ 0) :
    T n (jouk w) = (w^n+(w⁻¹)^n)/2 := by
  induction n using Nat.twoStepInduction with
  | zero => rw [T];norm_num
  | one => rw [T,pow_one,pow_one,jouk]
  | more n h₁ h₂ =>
    rw [T,h₁,h₂,jouk]
    simp only [pow_succ]
    linear_combination (w^n+(w⁻¹)^n)/2 * mul_inv_cancel₀ hw

def Expansion (P : ℂ → ℂ) : Prop :=
  ∃ N : ℕ, ∃ a : ℕ → ℂ, ∀ z, P z = ∑ k ∈ Finset.range N, a k*T k z

variable {P Q : ℂ → ℂ}

theorem basis (n : ℕ) : Expansion (T n) := by
  refine ⟨n+1,fun k => if k=n then 1 else 0, fun z => ?_⟩
  simp [ite_mul]

theorem scalar (a : ℂ) (h : Expansion P) : Expansion (fun z => a*P z) := by
  obtain ⟨N,p,hp⟩ := h
  refine ⟨N,fun k => a*p k,fun z => ?_⟩
  simp only [hp,Finset.mul_sum,mul_assoc]

theorem const (a : ℂ) : Expansion (fun _ => a) := by
  simpa only [T,mul_one] using scalar a (basis 0)

theorem longer (h : Expansion P) : ∃ N : ℕ, ∃ a : ℕ → ℂ, ∀ M ≥ N, ∀ z,
    P z = ∑ k ∈ Finset.range M, a k*T k z := by
  obtain ⟨N,a,ha⟩ := h
  refine ⟨N,fun k => if k < N then a k else 0,fun M hM z => ?_⟩
  induction M,hM using Nat.le_induction with
  | base =>
    rw [ha]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [if_pos (Finset.mem_range.mp hk)]
  | succ M hM ih =>
    simpa only [Finset.sum_range_succ,if_neg (not_lt.mpr hM),zero_mul,add_zero] using ih

theorem plus (hp : Expansion P) (hq : Expansion Q) : Expansion (fun z => P z+Q z) := by
  obtain ⟨N,a,ha⟩ := longer hp
  obtain ⟨M,b,hb⟩ := longer hq
  refine ⟨N+M,fun k => a k+b k,fun z => ?_⟩
  simp only [ha (N+M) (by omega),hb (N+M) (by omega),add_mul,Finset.sum_add_distrib]

theorem finite_sum {f : ℕ → ℂ → ℂ} (h : ∀ i, Expansion (f i)) (N : ℕ) :
    Expansion (fun z => ∑ k ∈ Finset.range N, f k z) := by
  induction N with
  | zero => simpa using const 0
  | succ N ih =>
    simp only [Finset.sum_range_succ]
    exact plus ih (h N)

theorem times_basis (n : ℕ) : Expansion (fun z => z*T n z) := by
  cases n with
  | zero => simpa only [T,mul_one] using basis 1
  | succ n =>
    have he : (fun z => z*T (n+1) z) = (fun z => (1/2:ℂ)*(T (n+2) z+T n z)) := by
      funext z
      rw [show T (n+2) z = 2*z*T (n+1) z-T n z by rw [T]]
      ring
    rw [he]
    exact scalar _ (plus (basis _) (basis _))

theorem times (h : Expansion P) : Expansion (fun z => z*P z) := by
  obtain ⟨N,a,ha⟩ := h
  have hh := finite_sum (f:=fun k z => a k*(z*T k z))
    (fun k => scalar _ (times_basis k)) N
  simp only [ha,Finset.mul_sum,mul_left_comm _ (a _)]
  exact hh

theorem power (n : ℕ) : Expansion (fun z => z^n) := by
  induction n with
  | zero => simpa only [pow_zero] using const 1
  | succ n ih =>
    simp only [pow_succ']
    exact times ih

theorem power_series (a : ℕ → ℂ) (N : ℕ) :
    Expansion (fun z => ∑ k ∈ Finset.range N, z^k*a k) := by
  simp only [mul_comm _ (a _)]
  exact finite_sum (f:=fun k z => a k*z^k) (fun k => scalar _ (power k)) N

end Ellipse

end Wits.Gaussian.V14.Phase
end
end

/-! ### V14PhaseEllipseMonomials -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

namespace Ellipse

def step (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => 2*a j

def pad (a : ℕ → ℝ) (N j : ℕ) := if j < N then a j else 0

theorem pad_sum (a : ℕ → ℝ) (f : ℝ → ℕ → ℝ) (hf : ∀ j, f 0 j = 0) (N : ℕ) :
    ∑ j ∈ Finset.range (N+2), f (pad a N j) j =
      ∑ j ∈ Finset.range N, f (a j) j := by
  rw [Finset.sum_range_succ,Finset.sum_range_succ]
  simp only [pad,show ¬N+1<N by omega,lt_self_iff_false,if_false,hf,add_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [if_pos (Finset.mem_range.mp hj)]

theorem step_value (a : ℕ → ℝ) (x : ℝ) (N : ℕ) :
    ∑ j ∈ Finset.range (N+1), step a j*x^j =
      2*x*(∑ j ∈ Finset.range N, a j*x^j) := by
  rw [Finset.sum_range_succ',Finset.mul_sum]
  simp only [step,zero_mul,add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_succ]
  ring

theorem step_abs (a : ℕ → ℝ) (N : ℕ) :
    ∑ j ∈ Finset.range (N+1), |step a j| =
      2*(∑ j ∈ Finset.range N, |a j|) := by
  rw [Finset.sum_range_succ',Finset.mul_sum]
  simp [step,abs_mul]

def growth := 1 + Real.sqrt 2

theorem growth_bounds : 1 ≤ growth ∧ growth ≤ 2.415 := by
  unfold growth
  constructor
  · linarith only [Real.sqrt_nonneg 2]
  nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem growth_step (n : ℕ) : 2*growth^(n+1) + growth^n = growth^(n+2) := by
  have h : growth^2 = 2*growth + 1 := by
    unfold growth
    linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [pow_add growth n 2,h,pow_succ];ring

theorem monomials (n : ℕ) : ∃ a : ℕ → ℝ,
    (∀ x, cheb n x = ∑ j ∈ Finset.range (n+1), a j*x^j) ∧
    ∑ j ∈ Finset.range (n+1), |a j| ≤ growth^n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    refine ⟨fun _ => 1,?_⟩
    simp [cheb]
  | one =>
    refine ⟨fun j => if j=1 then 1 else 0,?_⟩
    simpa [cheb,Finset.sum_range_succ] using growth_bounds.1
  | more n h₁ h₂ =>
    obtain ⟨a,ha,hA⟩ := h₁
    obtain ⟨b,hb,hB⟩ := h₂
    refine ⟨fun j => step b j-pad a (n+1) j,?_,?_⟩
    · intro x
      simp only [sub_mul,Finset.sum_sub_distrib]
      rw [step_value,pad_sum a (fun u j => u*x^j) (by simp) (n+1),recur,ha,hb]
    refine (Finset.sum_le_sum fun j _ => abs_sub (step b j) (pad a (n+1) j)).trans ?_
    rw [Finset.sum_add_distrib,step_abs,pad_sum a (fun u _ => |u|) (by simp) (n+1),
      ← growth_step]
    exact add_le_add (mul_le_mul_of_nonneg_left hB (by norm_num)) hA

end Ellipse

end Wits.Gaussian.V14.Phase
end
end
