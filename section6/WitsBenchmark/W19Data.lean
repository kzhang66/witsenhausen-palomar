/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.W19Far_M

@[expose] public section

/-! The real row quantities, and their form in terms of the cell moments. -/
namespace W19
open Finset
set_option autoImplicit false

/-- Real content of a panel: node weights and signals of the cells, centres, reference logarithms,
the logarithms and signals of the two ends at each cut, and the lifts. -/
structure Data where
  C : ℕ
  W : ℕ → Fin 48 → ℝ
  u : ℕ → Fin 48 → ℝ
  U : ℕ → ℝ
  τ : ℕ → ℝ
  L : ℕ → Bool → ℝ
  v : ℕ → Bool → ℝ
  q : ℕ → ℕ → ℝ

namespace Data
noncomputable section
variable (D : Data)
def β (i : ℕ) (k : Fin 48) : ℝ := D.u i k - D.U i
def ω (i : ℕ) (k : Fin 48) : ℝ := D.W i k * Real.exp (-(D.β i k^2/2) - D.τ i)
/-- Density of a node, without the common normalizing factor. -/
def ν (y : ℝ) (i : ℕ) (k : Fin 48) : ℝ := D.W i k * Real.exp (-((y-D.u i k)^2/2))
def mass (y : ℝ) : ℝ := ∑ i ∈ range D.C, ∑ k, D.ν y i k
def mean (y : ℝ) : ℝ := (∑ i ∈ range D.C, ∑ k, D.ν y i k * (y-D.u i k)) / D.mass y
def column (y h : ℝ) (i : ℕ) : ℝ := ∑ k, ((h-(y-D.u i k))*(y-D.u i k)+1) * D.ν y i k
def side (y h : ℝ) (f : ℕ) (e : Bool) : ℝ :=
  0.2 * Real.exp (-((y-D.v f e)^2/2)+D.L f e) * (h-(y-D.v f e))
/-- The displacement speed of column `c` at cut `f`, seen from cell `i`, times the Jacobian. -/
def speed (y J : ℝ) (f c i : ℕ) : ℝ :=
  (D.side y (D.mean y) f false - D.side y (D.mean y) f true +
    ∑ j ∈ range D.C, D.column y (D.mean y) j * (D.q j c - D.q i c)) / D.mass y * J

/-! With a common factor `exp T` removed. -/
def G (y T : ℝ) (i : ℕ) : ℝ := Real.exp (-((y-D.U i)^2/2) + D.τ i - T)
def P (y : ℝ) (i s : ℕ) : ℝ := cellP (D.ω i) (D.β i) (y-D.U i) s
def den (y T : ℝ) : ℝ := ∑ i ∈ range D.C, D.G y T i * D.P y i 0
def num (y T : ℝ) (w : ℕ) : ℝ :=
  ∑ i ∈ range D.C, D.G y T i * ((D.U w-D.U i) * D.P y i 0 - D.P y i 1)
def colT (y T h : ℝ) (i : ℕ) : ℝ :=
  D.G y T i * (D.P y i 0 + (h-(y-D.U i))*((y-D.U i)*D.P y i 0 - D.P y i 1) +
    ((y-D.U i)*D.P y i 1 - D.P y i 2))
def sideT (y T h : ℝ) (f : ℕ) (e : Bool) : ℝ :=
  0.2 * Real.exp (-((y-D.v f e)^2/2)+D.L f e-T) * (h-(y-D.v f e))

theorem nu_eq (y T : ℝ) (i : ℕ) (k : Fin 48) : D.ν y i k =
    Real.exp T * (D.G y T i * (D.ω i k * Real.exp ((y-D.U i)*D.β i k))) := by
  have h : Real.exp (-((y-D.u i k)^2/2)) = Real.exp T *
      (Real.exp (-((y-D.U i)^2/2) + D.τ i - T) *
        (Real.exp (-(D.β i k^2/2) - D.τ i) * Real.exp ((y-D.U i)*D.β i k))) := by
    rw [←Real.exp_add,←Real.exp_add,←Real.exp_add]
    congr 1
    unfold β
    ring
  unfold ν G ω
  rw [h]
  ring

theorem off_eq (y : ℝ) (i : ℕ) (k : Fin 48) : y-D.u i k = (y-D.U i)-D.β i k := by
  unfold β
  ring

theorem nu_sum (y T : ℝ) (i : ℕ) (a b c : ℝ) :
    ∑ k, D.ν y i k * (a + b*D.β i k + c*D.β i k^2) =
      Real.exp T * (D.G y T i * (a*D.P y i 0 + b*D.P y i 1 + c*D.P y i 2)) := by
  unfold P cellP
  simp only [D.nu_eq y T i,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  ring

theorem sum_zero (y T : ℝ) (i : ℕ) : ∑ k, D.ν y i k = Real.exp T * (D.G y T i * D.P y i 0) := by
  have h := D.nu_sum y T i 1 0 0
  simpa using h

theorem sum_one (y T : ℝ) (i : ℕ) : ∑ k, D.ν y i k * (y-D.u i k) =
    Real.exp T * (D.G y T i * ((y-D.U i)*D.P y i 0 - D.P y i 1)) := by
  have h := D.nu_sum y T i (y-D.U i) (-1) 0
  have h₁ : ∀ k, y-D.u i k = (y-D.U i) + (-1)*D.β i k + 0*D.β i k^2 := fun k => by
    rw [D.off_eq]
    ring
  simp only [h₁]
  rw [h]
  ring

theorem column_eq (y T h : ℝ) (i : ℕ) : D.column y h i = Real.exp T * D.colT y T h i := by
  unfold column colT
  have h₀ := D.nu_sum y T i ((h-(y-D.U i))*(y-D.U i)+1) (-(h-(y-D.U i))+(y-D.U i)) (-1)
  have h₁ : ∀ k, ((h-(y-D.u i k))*(y-D.u i k)+1) * D.ν y i k =
      D.ν y i k * (((h-(y-D.U i))*(y-D.U i)+1) + (-(h-(y-D.U i))+(y-D.U i))*D.β i k +
        (-1)*D.β i k^2) := fun k => by
    rw [D.off_eq]
    ring
  simp only [h₁]
  rw [h₀]
  ring

theorem side_eq (y T h : ℝ) (f : ℕ) (e : Bool) :
    D.side y h f e = Real.exp T * D.sideT y T h f e := by
  unfold side sideT
  have h₁ : Real.exp (-((y-D.v f e)^2/2)+D.L f e) =
      Real.exp T * Real.exp (-((y-D.v f e)^2/2)+D.L f e-T) := by
    rw [←Real.exp_add]
    congr 1
    ring
  rw [h₁]
  ring

theorem mass_eq (y T : ℝ) : D.mass y = Real.exp T * D.den y T := by
  unfold mass den
  rw [mul_sum]
  exact sum_congr rfl fun i _ => D.sum_zero y T i

theorem mean_eq (y T : ℝ) (w : ℕ) (h : D.den y T ≠ 0) :
    D.mean y = (y-D.U w) + D.num y T w / D.den y T := by
  have h₁ : ∑ i ∈ range D.C, ∑ k, D.ν y i k * (y-D.u i k) =
      Real.exp T * ((y-D.U w)*D.den y T + D.num y T w) := by
    unfold den num
    rw [mul_sum,←sum_add_distrib,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [D.sum_one y T i]
    ring
  unfold mean
  rw [h₁,D.mass_eq y T,mul_div_mul_left _ _ (Real.exp_pos T).ne',add_div,
    mul_div_cancel_right₀ _ h]

theorem speed_eq (y T J : ℝ) (f c i : ℕ) : D.speed y J f c i =
    D.sideT y T (D.mean y) f false * (J/D.den y T) - D.sideT y T (D.mean y) f true * (J/D.den y T) +
      ∑ j ∈ range D.C, D.colT y T (D.mean y) j * (J/D.den y T) * (D.q j c - D.q i c) := by
  unfold speed
  have h₁ : D.side y (D.mean y) f false - D.side y (D.mean y) f true +
      ∑ j ∈ range D.C, D.column y (D.mean y) j * (D.q j c - D.q i c) =
      Real.exp T * (D.sideT y T (D.mean y) f false - D.sideT y T (D.mean y) f true +
        ∑ j ∈ range D.C, D.colT y T (D.mean y) j * (D.q j c - D.q i c)) := by
    rw [D.side_eq y T,D.side_eq y T,mul_add,mul_sub,mul_sum]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [D.column_eq y T]
    ring
  rw [h₁,D.mass_eq y T,mul_div_mul_left _ _ (Real.exp_pos T).ne']
  have h₂ : ∑ j ∈ range D.C, D.colT y T (D.mean y) j * (J/D.den y T) * (D.q j c - D.q i c) =
      (∑ j ∈ range D.C, D.colT y T (D.mean y) j * (D.q j c - D.q i c)) * (J/D.den y T) := by
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    ring
  rw [h₂]
  ring

/-- `colT` as a sum over the nodes. -/
theorem colT_sum (y T h : ℝ) (i : ℕ) : D.colT y T h i =
    ∑ k, Real.exp (-T) * D.ν y i k * ((h-(y-D.u i k))*(y-D.u i k)+1) := by
  have h₁ := D.column_eq y T h i
  have h₂ : D.colT y T h i = Real.exp (-T) * D.column y h i := by
    rw [h₁,←mul_assoc,←Real.exp_add]
    simp
  rw [h₂]
  unfold column
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  ring
theorem den_term (y T : ℝ) (i : ℕ) : D.G y T i * D.P y i 0 =
    ∑ k, Real.exp (-T) * D.ν y i k * 1 := by
  have h₁ := D.sum_zero y T i
  have h₂ : D.G y T i * D.P y i 0 = Real.exp (-T) * ∑ k, D.ν y i k := by
    rw [h₁,←mul_assoc,←Real.exp_add]
    simp
  rw [h₂,mul_sum]
  exact sum_congr rfl fun k _ => by ring
theorem num_term (y T : ℝ) (w i : ℕ) : D.G y T i * ((D.U w-D.U i)*D.P y i 0 - D.P y i 1) =
    ∑ k, Real.exp (-T) * D.ν y i k * (D.U w - D.u i k) := by
  have h₁ := D.nu_sum y T i (D.U w-D.U i) (-1) 0
  have h₂ : D.G y T i * ((D.U w-D.U i)*D.P y i 0 - D.P y i 1) =
      Real.exp (-T) * ∑ k, D.ν y i k * ((D.U w-D.U i) + (-1)*D.β i k + 0*D.β i k^2) := by
    rw [h₁,←mul_assoc,←Real.exp_add,neg_add_cancel,Real.exp_zero]
    ring
  rw [h₂,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  unfold β
  ring
end
end Data
end W19
