/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E18Mesh_M
public import WitsBenchmark.E18Holo
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section

/-! Claim E.18. Chebyshev sums at a complex phase, and certified majorants of
their size, their derivative and their imaginary part. The majorants are natural
numbers in units of 1e-6 and are propagated along the coefficient list. -/
open Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Extension
set_option autoImplicit false
set_option maxHeartbeats 800000
open Bernstein.Tables Bernstein.Recurrence

def T : ℕ → ℂ → ℂ
  | 0,_ => 1
  | 1,z => z
  | n+2,z => 2*z*T (n+1) z-T n z
def D : ℕ → ℂ → ℂ
  | 0,_ => 0
  | 1,_ => 1
  | n+2,z => 2*T (n+1) z+2*z*D (n+1) z-D n z

theorem T_deriv (n : ℕ) (z : ℂ) : HasDerivAt (T n) (D n z) z := by
  induction n using Nat.twoStepInduction with
  | zero => exact hasDerivAt_const z 1
  | one => exact hasDerivAt_id' z
  | more n ha hb =>
    refine HasDerivAt.congr_deriv (((((hasDerivAt_id' z).const_mul 2).mul hb).sub ha)) (Eq.symm ?_)
    rw [D,mul_one]

theorem T_diff (n : ℕ) : Differentiable ℂ (T n) := fun z => (T_deriv n z).differentiableAt

theorem D_diff (n : ℕ) : Differentiable ℂ (D n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact differentiable_const 0
  | one => exact differentiable_const 1
  | more n ha hb =>
    have h1 := T_diff (n+1)
    have h2 : D (n+2) = fun z => 2*T (n+1) z+2*z*D (n+1) z-D n z := rfl
    rw [h2]
    fun_prop

theorem T_real (n : ℕ) (x : ℝ) : T n x = (Outer.cheb n x:ℂ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [T,Outer.cheb]
  | one => simp [T,Outer.cheb]
  | more n ha hb => rw [T,Outer.cheb,ha,hb]; push_cast; rfl

theorem cheb_same (n : ℕ) (x : ℝ) : Outer.cheb n x = cheb n x := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n ha hb => rw [Outer.cheb,cheb,ha,hb]

theorem D_real (n : ℕ) (x d : ℝ) : (d:ℂ)*D n x = (tangent x d n:ℂ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [D,tangent]
  | one => simp [D,tangent]
  | more n ha hb =>
    rw [D,tangent]
    push_cast
    rw [←ha,←hb,T_real,cheb_same]
    ring

theorem T_unit (n : ℕ) {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1) : |Outer.cheb n z| ≤ 1 := by
  have h (t : ℝ) (n : ℕ) : Outer.cheb n (Real.cos t) = Real.cos (n*t) := by
    induction n using Nat.twoStepInduction with
    | zero => simp [Outer.cheb]
    | one => simp [Outer.cheb]
    | more n ha hb =>
      rw [Outer.cheb,ha,hb]
      push_cast
      have h₁ := Real.cos_add ((n+1)*t) t
      have h₂ := Real.cos_sub ((n+1)*t) t
      rw [show ((n:ℝ)+1)*t+t = (n+2)*t by ring] at h₁
      rw [show ((n:ℝ)+1)*t-t = n*t by ring] at h₂
      linear_combination -h₁-h₂
  rw [←Real.cos_arccos hz.1 hz.2,h]
  exact Real.abs_cos_le_one _

/-! One-dimensional sums. -/

def dotC (F : ℕ → ℂ) (k : ℕ) : List ℤ → ℂ
  | [] => 0
  | a::l => F k*(Outer.ordinate a:ℂ)+dotC F (k+1) l
def polyC (F G : ℕ → ℂ) (k : ℕ) : Outer.Polynomial → ℂ
  | [] => 0
  | l::p => G k*dotC F 0 l+polyC F G (k+1) p

/-- Majorants in units of 1e-6: two values and two derivatives. -/
structure Mark where
  t₀ : ℕ
  t₁ : ℕ
  d₀ : ℕ
  d₁ : ℕ

def Mark.next (A : ℕ) (s : Mark) : Mark :=
  ⟨s.t₁,2*A*s.t₁/100+1+s.t₀,s.d₁,2*s.t₁+2*A*s.d₁/100+1+s.d₀⟩
def mark (A : ℕ) : ℕ → Mark
  | 0 => ⟨10^6,A*10^4,0,10^6⟩
  | n+1 => (mark A n).next A

def charge (sel : Mark → ℕ) (A : ℕ) (s : Mark) : List ℤ → ℕ
  | [] => 0
  | a::l => sel s*a.natAbs+charge sel A (s.next A) l
def wide (sel : Mark → ℕ) (A : ℕ) (g : ℕ → ℕ) (k : ℕ) : Outer.Polynomial → ℕ
  | [] => 0
  | l::p => g k*charge sel A (mark A 0) l+wide sel A g (k+1) p

theorem mark_ok {A : ℕ} {x : ℂ} (hx : ‖x‖ ≤ (A:ℝ)/100) (n : ℕ) :
    ‖T n x‖*10^6 ≤ (mark A n).t₀ ∧ ‖T (n+1) x‖*10^6 ≤ (mark A n).t₁ ∧
    ‖D n x‖*10^6 ≤ (mark A n).d₀ ∧ ‖D (n+1) x‖*10^6 ≤ (mark A n).d₁ ∧
    |(T n x).im| * 10^6 ≤ |x.im| * (mark A n).d₀ ∧ |(T (n+1) x).im| * 10^6 ≤ |x.im| * (mark A n).d₁ := by
  induction n with
  | zero =>
    simp only [mark,T,D,zero_add]
    norm_num
    linarith only [hx]
  | succ n ih =>
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := ih
    have up (a : ℕ) : 2*(A:ℝ)*a/100 ≤ ((2*A*a/100+1:ℕ):ℝ) := by
      have h : 2*A*a < (2*A*a/100+1)*100 := by omega
      have h' : ((2*A*a:ℕ):ℝ) ≤ (((2*A*a/100+1)*100:ℕ):ℝ) := by exact_mod_cast h.le
      rw [Nat.cast_mul _ 100] at h'
      push_cast at h' ⊢
      linarith only [h']
    have hn := norm_nonneg x
    have hi := abs_nonneg x.im
    have h2 : ‖(2:ℂ)‖ = (2:ℝ) := by norm_num
    simp only [mark,Mark.next]
    refine ⟨h₂,?_,h₄,?_,h₆,?_⟩
    · have h := norm_sub_le (2*x*T (n+1) x) (T n x)
      rw [norm_mul,norm_mul,h2] at h
      have hm := mul_le_mul hx h₂ (by positivity) (by positivity)
      have hu := up (mark A n).t₁
      rw [Nat.cast_add]
      change ‖2*x*T (n+1) x-T n x‖*10^6 ≤ _
      linarith only [h,hm,hu,h₁]
    · have h := norm_sub_le (2*T (n+1) x+2*x*D (n+1) x) (D n x)
      have h' := norm_add_le (2*T (n+1) x) (2*x*D (n+1) x)
      rw [norm_mul,norm_mul,norm_mul,h2] at h'
      have hm := mul_le_mul hx h₄ (by positivity) (by positivity)
      have hu := up (mark A n).d₁
      rw [show 2*(mark A n).t₁+2*A*(mark A n).d₁/100+1+(mark A n).d₀ =
        2*(mark A n).t₁+(2*A*(mark A n).d₁/100+1)+(mark A n).d₀ by omega,Nat.cast_add,Nat.cast_add]
      push_cast at hu ⊢
      change ‖2*T (n+1) x+2*x*D (n+1) x-D n x‖*10^6 ≤ _
      linarith only [h,h',hm,hu,h₂,h₃]
    have he : (T (n+1+1) x).im =
        2*(x.re*(T (n+1) x).im+x.im*(T (n+1) x).re)-(T n x).im := by
      change (2*x*T (n+1) x-T n x).im = _
      rw [Complex.sub_im,mul_assoc,Complex.mul_im,Complex.mul_im]
      norm_num
    have ha : |(T (n+1+1) x).im| ≤
        2*(‖x‖*|(T (n+1) x).im|+|x.im| * ‖T (n+1) x‖)+|(T n x).im| := by
      rw [he]
      refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (by norm_num)
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hi)
    have hm := mul_le_mul hx h₆ (by positivity) (by positivity)
    have hu := mul_le_mul_of_nonneg_left (up (mark A n).d₁) hi
    have ht := mul_le_mul_of_nonneg_left h₂ hi
    rw [show 2*(mark A n).t₁+2*A*(mark A n).d₁/100+1+(mark A n).d₀ =
      2*(mark A n).t₁+(2*A*(mark A n).d₁/100+1)+(mark A n).d₀ by omega,Nat.cast_add,Nat.cast_add]
    push_cast at hu ⊢
    linarith only [ha,hm,hu,ht,h₅]

/-- The two gauges used below: the norm and the imaginary part. -/
structure Gauge (N : ℂ → ℝ) : Prop where
  zero : N 0 = 0
  add : ∀ z w, N (z+w) ≤ N z+N w
  real : ∀ (a : ℝ) z, N ((a:ℂ)*z) = |a| * N z
  pos : ∀ z, 0 ≤ N z

theorem gauge_norm : Gauge (fun z : ℂ => ‖z‖) :=
  ⟨norm_zero,norm_add_le,fun a z => by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs],norm_nonneg⟩
theorem gauge_im : Gauge (fun z : ℂ => |z.im|) :=
  ⟨by simp,fun z w => by simpa only [Complex.add_im] using abs_add_le z.im w.im,
    fun a z => by rw [Complex.im_ofReal_mul,abs_mul],fun z => abs_nonneg _⟩

theorem ordinate_abs (a : ℤ) : |Outer.ordinate a| * (Outer.scale:ℝ) = (a.natAbs:ℝ) := by
  have h : (0:ℝ) < (Outer.scale:ℝ) := by norm_num [Outer.scale]
  rw [Outer.ordinate,abs_div,abs_of_pos h,div_mul_cancel₀ _ h.ne',Nat.cast_natAbs,Int.cast_abs]

theorem Gauge.dot {N : ℂ → ℝ} (hN : Gauge N) {F : ℕ → ℂ} {sel : Mark → ℕ} {A : ℕ} {c : ℝ}
    (hF : ∀ k, N (F k)*10^6 ≤ c*sel (mark A k)) (k : ℕ) (l : List ℤ) :
    N (dotC F k l)*(10^6*Outer.scale) ≤ c*charge sel A (mark A k) l := by
  induction l generalizing k with
  | nil => simp [dotC,charge,hN.zero]
  | cons a l ih =>
    have h₁ := ih (k+1)
    have h₂ := hN.add (F k*(Outer.ordinate a:ℂ)) (dotC F (k+1) l)
    rw [mul_comm (F k),hN.real] at h₂
    have h₃ := mul_le_mul_of_nonneg_right (hF k) (Nat.cast_nonneg (α := ℝ) a.natAbs)
    rw [←ordinate_abs a] at h₃
    rw [dotC,charge]
    rw [mul_comm (F k)]
    have hs : (0:ℝ) ≤ 10^6*Outer.scale := by positivity
    have h₄ := mul_le_mul_of_nonneg_right h₂ hs
    have h₅ : (charge sel A (mark A (k+1)) l:ℝ) = charge sel A ((mark A k).next A) l := rfl
    rw [h₅] at h₁
    push_cast
    rw [←ordinate_abs a]
    linarith only [h₁,h₃,h₄]

theorem Gauge.poly {N : ℂ → ℝ} (hN : Gauge N) {F : ℕ → ℂ} {sel : Mark → ℕ} {A : ℕ} {c : ℝ}
    (hF : ∀ k, N (F k)*10^6 ≤ c*sel (mark A k)) {γ : ℕ → ℝ} {g : ℕ → ℕ} {u : ℝ}
    (hγ : ∀ k, |γ k| * u ≤ g k) (hu : 0 ≤ u) (k : ℕ) (p : Outer.Polynomial) :
    N (polyC F (fun k => (γ k:ℂ)) k p)*(u*(10^6*Outer.scale)) ≤ c*wide sel A g k p := by
  induction p generalizing k with
  | nil => simp [polyC,wide,hN.zero]
  | cons l p ih =>
    have h₁ := ih (k+1)
    have h₂ := hN.add ((γ k:ℂ)*dotC F 0 l) (polyC F (fun k => (γ k:ℂ)) (k+1) p)
    rw [hN.real] at h₂
    have h₃ := hN.dot hF 0 l
    have h₄ : 0 ≤ N (dotC F 0 l)*(10^6*Outer.scale) := mul_nonneg (hN.pos _) (by positivity)
    have h₅ := mul_le_mul (hγ k) h₃ h₄ (Nat.cast_nonneg _)
    have h₆ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ u*(10^6*(Outer.scale:ℝ)) by positivity)
    rw [polyC,wide]
    push_cast
    linarith only [h₁,h₅,h₆]

/-! Dependence on the phase and on the cell coordinate. -/

section holo
variable {P : Type} [TopologicalSpace P] {V : Set (ℂ × P)}

theorem dot_holo {F : ℕ → ℂ → P → ℂ} (hF : ∀ k, Holo V (F k)) (k : ℕ) (l : List ℤ) :
    Holo V (fun x p => dotC (fun k => F k x p) k l) := by
  induction l generalizing k with
  | nil => exact Holo.const 0
  | cons a l ih => exact ((hF k).mul (Holo.const _)).add (ih (k+1))

theorem poly_holo {F G : ℕ → ℂ → P → ℂ} (hF : ∀ k, Holo V (F k)) (hG : ∀ k, Holo V (G k))
    (k : ℕ) (p : Outer.Polynomial) :
    Holo V (fun x q => polyC (fun k => F k x q) (fun k => G k x q) k p) := by
  induction p generalizing k with
  | nil => exact Holo.const 0
  | cons l p ih => exact ((hG k).mul (dot_holo hF 0 l)).add (ih (k+1))
end holo

/-! Agreement with the real definitions. -/

theorem dot_real (x : ℝ) (k : ℕ) (l : List ℤ) :
    dotC (fun k => T k x) k l = (Outer.evaluate x Outer.ordinate k l:ℂ) := by
  induction l generalizing k with
  | nil => simp [dotC,Outer.evaluate]
  | cons a l ih => rw [dotC,Outer.evaluate,ih,T_real]; push_cast; rfl

theorem dot_tangent (x d : ℝ) (k : ℕ) (l : List ℤ) :
    (d:ℂ)*dotC (fun k => D k x) k l = (exactDot (tangent x d) k l:ℂ) := by
  induction l generalizing k with
  | nil => simp [dotC,exactDot]
  | cons a l ih =>
    rw [dotC,exactDot]
    push_cast
    rw [←ih,←D_real]
    ring

theorem dot_values (x : ℝ) (k : ℕ) (l : List ℤ) :
    dotC (fun k => T k x) k l = (exactDot (valuesAt x) k l:ℂ) := by
  induction l generalizing k with
  | nil => simp [dotC,exactDot]
  | cons a l ih => rw [dotC,exactDot,ih,T_real,cheb_same]; push_cast; rfl

theorem poly_real (x z : ℝ) (k : ℕ) (p : Outer.Polynomial) :
    polyC (fun k => T k x) (fun k => T k z) k p =
      (Outer.evaluate z (Outer.evaluate x Outer.ordinate 0) k p:ℂ) := by
  induction p generalizing k with
  | nil => simp [polyC,Outer.evaluate]
  | cons l p ih => rw [polyC,Outer.evaluate,ih,T_real,dot_real]; push_cast; rfl

theorem velocity_real (x z d a : ℝ) (k : ℕ) (p : Outer.Polynomial) :
    (d:ℂ)*polyC (fun k => D k x) (fun k => T k z) k p-
      (a:ℂ)*polyC (fun k => T k x) (fun k => D k z) k p =
      (Bernstein.Tables.total (velocityValue x z d a) k p:ℂ) := by
  induction p generalizing k with
  | nil => simp [polyC,Bernstein.Tables.total]
  | cons l p ih =>
    rw [polyC,polyC,Bernstein.Tables.total,velocityValue]
    push_cast
    rw [←ih,←dot_tangent,←dot_values,←D_real k z 1,T_real k z,cheb_same]
    push_cast
    ring

end Wits.Gaussian.V14.Interpolation.Extension
