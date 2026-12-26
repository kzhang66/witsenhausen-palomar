/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingMills
public import WitsBenchmark.V14SavingPureCheckMills

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ α β : ℝ}

namespace Hard.Price

open Central

def coef (x n : ℕ) : ℕ × ℕ := (convertPair x n).1

theorem coef_step (x n : ℕ) :
    coef x (n+2) = pairStep x n (coef x n) (coef x (n+1)) := by
  unfold coef
  rw [convertPair,convertPair]

theorem coef_identity (p : Parameters) (x n : ℕ) (hx : a=(x:ℝ)/2000) :
    (-2000:ℝ)^n*integralMoment p n a =
    ((coef x n).1:ℝ)*Geo.tail p a-25*((coef x n).2:ℝ)*dens p a := by
  induction n using Nat.twoStepInduction with
  | zero => simp [integralMoment,coef,convertPair]
  | one => simp only [integralMoment,coef,convertPair,hx];push_cast;ring
  | more n ih ik =>
    rw [coef_step,moment_step]
    simp only [pairStep,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    have hm : (x:ℝ)=2000*a := by linarith only [hx]
    calc
      _ = x*((-2000:ℝ)^(n+1)*integralMoment p (n+1) a)+
          100000000*((n:ℝ)+1)*((-2000:ℝ)^n*integralMoment p n a) := by
        rw [hm]
        ring
      _ = _ := by rw [ih,ik];ring

theorem mean_numeric (hp : p.σ=5) (j : ℕ) (hj : j < 272) :
    let x := ((16400+50*j:ℕ):ℝ)/2000
    asDyadic (mmean j) ≤ 25*dens p x/Geo.tail p x-x := by
  let X := 16400+50*j
  let x : ℝ := (X:ℝ)/2000
  let A₁ := (coef X 71).1
  let B₁ := (coef X 71).2
  have h := all_means ⟨j,hj⟩
  change 0 < B₁ ∧ (X*scale+2000*mmean j)*B₁ ≤ 2000*scale*A₁ at h
  have h₁ : 0 < (B₁:ℝ) := by exact_mod_cast h.1
  have h₂ : ((X:ℝ)*scale+2000*(mmean j:ℝ))*B₁ ≤ 2000*(scale:ℝ)*A₁ := by exact_mod_cast h.2
  have ht : (asDyadic (mmean j)+x)*B₁ ≤ (A₁:ℝ) := by
    clear h h₁
    clear_value A₁ B₁
    unfold x asDyadic
    clear_value X
    generalize mmean j = M at h₂ ⊢
    norm_num [scale] at h₂ ⊢
    linarith only [h₂]
  have he : (-2000:ℝ)^71*integralMoment p 71 x =
      (A₁:ℝ)*Geo.tail p x-25*(B₁:ℝ)*dens p x := coef_identity p X 71 rfl
  have hn := mul_nonpos_of_nonpos_of_nonneg (show (-2000:ℝ)^71 ≤ 0 by norm_num)
    (positive_moment hp 71 x)
  rw [he] at hn
  change asDyadic (mmean j) ≤ 25*dens p x/Geo.tail p x-x
  rw [le_sub_iff_add_le,le_div_iff₀ (Geo.tpos p _)]
  apply le_of_mul_le_mul_right _ h₁
  linarith only [hn,mul_le_mul_of_nonneg_right ht (Geo.tpos p x).le]

theorem means_proven (hp : p.σ=5) (n : ℕ) (hn : n < 11963) : MeanCap p n := by
  have hm := (checked11963 n hn).1
  let u := row n
  change Good u at hm
  obtain ⟨_,_,_,_,_,_,_,_,h₁,_,h₂,h₃,_⟩ := hm
  let j := (R u-16150)/50
  have ht : 16400+50*j = R u+250 := by unfold j;omega
  have he : right n = ((16400+50*j:ℕ):ℝ)/2000 := by
    rw [ht,Nat.cast_add,Nat.cast_ofNat]
    rfl
  unfold MeanCap
  rw [he]
  exact mean_numeric hp j (by unfold j;omega)

end Hard.Price
end Wits.Gaussian.V14.Saving
