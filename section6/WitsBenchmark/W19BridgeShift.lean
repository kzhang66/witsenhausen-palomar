/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.W19BridgeSum
public import WitsBenchmark.V21Far_M

@[expose] public section

/-! The project's logistic shift at a mesh point is the shift of `W19Shift`: the steps are the
integers `cut i` with `b i = cut i/2^57`, the increments are `e (i+1)-e i`. -/
namespace W19.Bridge
open Finset
set_option autoImplicit false
set_option Elab.async false
open Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic (realY jac place mesh move atReal change)
variable {d : ℕ}

/-- Increments of the ordinates, zero outside the range. -/
noncomputable def inc (e : Fin (d+1) → ℝ) (i : ℕ) : ℝ := if h : i < d then e (⟨i,h⟩:Fin d).succ-e (⟨i,h⟩:Fin d).castSucc else 0
theorem inc_eq (e : Fin (d+1) → ℝ) (i : Fin d) : inc e i = e i.succ-e i.castSucc := dif_pos i.isLt

/-- The integer cut of step `i`. -/
def stepAt (l : List (ℤ × Q)) (i : ℕ) : ℤ × Q := l.getD i (0,zeroQ)

theorem stepSum_eq (f : ℝ → ℝ) (x : ℝ) (l : List (ℤ × Q)) (δ : ℕ → ℝ) :
    stepSum f x δ l = ∑ i ∈ range l.length, δ i*f (2*x-((stepAt l i).1:ℝ)/2^56) := by
  induction l generalizing δ with
  | nil => rfl
  | cons s l ih =>
    rw [stepSum,ih,List.length_cons,sum_range_succ',add_comm]
    rfl

/-- `HasS` from the entries one by one. -/
theorem hasS_of {S : Shape} {M : Marks S.L} (l : List (ℤ × Q)) (δ : ℕ → ℝ)
    (h : ∀ i < l.length, Mem S M 56 (δ i) (stepAt l i).2) : HasS S M δ l := by
  induction l generalizing δ with
  | nil => trivial
  | cons s l ih =>
    exact ⟨h 0 (Nat.succ_pos _),ih _ fun i hi => h (i+1) (Nat.succ_lt_succ hi)⟩

theorem atReal_eq (x c : ℝ) : atReal (x-c/2^57) = lg (2*x-c/2^56) := by
  unfold atReal lg
  have h : -2*(x-c/2^57) = -(2*x-c/2^56) := by ring
  rw [h]

theorem slope_eq (x c : ℝ) : (Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic.slope ((x:ℂ)-((c/2^57:ℝ):ℂ))).re = bell (2*x-c/2^56) := by
  have h₀ : 2*x-c/2^56 = 2*(x-c/2^57) := by ring
  rw [h₀,←Complex.ofReal_sub]
  generalize x-c/2^57 = y
  have hd : Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic.slope (y:ℂ) = ((2/(Real.exp y+Real.exp (-y))^2:ℝ):ℂ) := by
    unfold Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic.slope
      Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic.den
    push_cast
    rfl
  have ha := Real.exp_pos y
  have hb := Real.exp_pos (-y)
  have hab : Real.exp y*Real.exp (-y) = 1 := by rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
  have hl : lg (2*y) = Real.exp y/(Real.exp y+Real.exp (-y)) := by
    unfold lg
    have h : Real.exp (-(2*y)) = Real.exp (-y)*Real.exp (-y) := by
      rw [←Real.exp_add]
      congr 1
      ring
    rw [h,div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-Real.exp (-y))*hab
  have hl' : 1-lg (2*y) = Real.exp (-y)/(Real.exp y+Real.exp (-y)) := by
    rw [hl,eq_div_iff (by positivity),sub_mul,div_mul_cancel₀ _ (by positivity)]
    ring
  rw [hd,Complex.ofReal_re,bell,hl',hl]
  have h : 2*(Real.exp y/(Real.exp y+Real.exp (-y)))*(Real.exp (-y)/(Real.exp y+Real.exp (-y))) =
      2*(Real.exp y*Real.exp (-y))/(Real.exp y+Real.exp (-y))^2 := by
    field_simp
  rw [h,hab,mul_one]

section
variable {P : Panel} {b : Fin d → ℝ} (e : Fin (d+1) → ℝ)
variable (hl : P.steps.length = d) (hb : ∀ i : Fin d, b i = ((stepAt P.steps i).1:ℝ)/2^57)
include hl hb

theorem meshY_eq (j : ℤ) : meshY b e P.H j = shiftY P (e 0) (inc e) j := by
  unfold meshY shiftY realY move place
  rw [stepSum_eq,hl,Finset.sum_range]
  congr 2
  refine sum_congr rfl fun i _ => ?_
  rw [inc_eq,hb,atReal_eq]

theorem meshJ_eq (j : ℤ) : meshJ b e P.H j = shiftJ P (inc e) j := by
  unfold meshJ shiftJ jac change
  rw [stepSum_eq,hl,Finset.sum_range,Complex.add_re,Complex.one_re,Complex.re_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [Complex.re_ofReal_mul,inc_eq,hb,slope_eq]
  rfl

/-- The rows of the evaluator enclose the project's shifted mesh points and Jacobians. -/
theorem rows_mesh {M : Marks P.S.L} (hS : P.S.Fits) (hH : 0 < P.H) (h₀ : Mem P.S M 56 (e 0) P.base)
    (h : ∀ i : Fin d, Mem P.S M 56 (e i.succ-e i.castSucc) (stepAt P.steps i).2) :
    Rows P M (meshY b e P.H) (meshJ b e P.H) := by
  have h₁ := rows_ok hS hH h₀ (hasS_of P.steps (inc e) fun i hi => by
    have := h ⟨i,hl ▸ hi⟩
    rwa [←inc_eq] at this)
  have hY : meshY b e P.H = shiftY P (e 0) (inc e) := funext (meshY_eq e hl hb)
  have hJ : meshJ b e P.H = shiftJ P (inc e) := funext (meshJ_eq e hl hb)
  rw [hY,hJ]
  exact h₁
end

end W19.Bridge
