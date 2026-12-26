/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.R17Calc
public import WitsBenchmark.R17Sig

@[expose] public section

/-! E.17, risk tables by an analytic mesh, step 5: the paid amount at one observation below an
analytic function of the observation, at the exact gap `y`. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.R17
open Inward.Reach.Joint.CutData Inward.Reach.Joint.CutData.Sweep Inward.Reach.Joint.CutData.Sweep.Light.Risk
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
set_option maxHeartbeats 1000000
set_option autoImplicit false
variable {Φ : Measure ℝ} {v k y r β x S q l A G H P : ℝ} {m : ℕ}

theorem share_sig (β y x : ℝ) : shareAt β y x = sig (β+y*x-y^2/2) := by
  unfold shareAt lone sig
  rw [Real.exp_neg]
  have := Real.exp_pos (β+y*x-y^2/2)
  field_simp
  (try ring)

/-- `q^(m+l)`, linearly between two integers. -/
def qm (m : ℕ) (l q : ℝ) : ℝ := (1-l)*q^m+l*q^(m+1)
theorem qm_range (l₀ : 0 ≤ l) (l₁ : l ≤ 1) (q₀ : 0 ≤ q) (q₁ : q ≤ 1) : 0 ≤ qm m l q ∧ qm m l q ≤ 1 := by
  have h₁ := pow_le_one₀ (n:=m) q₀ q₁
  have h₂ := pow_le_one₀ (n:=m+1) q₀ q₁
  have h₃ : 0 ≤ q^m := pow_nonneg q₀ _
  have h₄ : 0 ≤ q^(m+1) := pow_nonneg q₀ _
  have h₅ : 0 ≤ 1-l := sub_nonneg.mpr l₁
  unfold qm
  exact ⟨by positivity,by linarith only [mul_le_mul_of_nonneg_left h₁ h₅,mul_le_mul_of_nonneg_left h₂ l₀]⟩
theorem bern (m : ℕ) (q₀ : 0 ≤ q) : 1-m*(1-q) ≤ q^m := by
  have := one_add_mul_le_pow (show (-2:ℝ) ≤ q-1 by linarith only [q₀]) m
  rw [add_sub_cancel] at this
  linarith only [this]
theorem qm_bern (l₀ : 0 ≤ l) (l₁ : l ≤ 1) (q₀ : 0 ≤ q) : 1-(m+l)*(1-q) ≤ qm m l q := by
  have h₁ := mul_le_mul_of_nonneg_left (bern m q₀) (sub_nonneg.mpr l₁)
  have h₂ := mul_le_mul_of_nonneg_left (bern (m+1) q₀) l₀
  push_cast at h₂
  unfold qm
  linarith only [h₁,h₂]

def Ax (k y x : ℝ) : ℝ := y+k*hC (y-x)
def Gx (k y S x : ℝ) : ℝ := k*(S+y*hB (y-x)+hD (y-x))
def Hx (k x : ℝ) : ℝ := k*hA x
/-- The analytic part of the square. -/
def Sq (A G H q P : ℝ) : ℝ := ((1-q)*(A+q*G))^2+2*((1-q)*(A+q*G))*(H*(q*P))

theorem BD_pos (hy : 4.2 ≤ y) (z : ℝ) : 0 ≤ y*hB z+hD z := by
  have h₁ := hD_hB z
  have h₂ := hB_low z
  have h₃ := mul_le_mul_of_nonneg_right hy (by linarith only [h₂] : 0 ≤ hB z)
  linarith only [h₁,h₂,h₃]

/-- Far term of the facing pair. -/
def farT (y x : ℝ) : ℝ := 8*cab y*Real.exp (4.2*(x-y-1.65))/0.9949
theorem farT_nonneg (hy : 0 ≤ y) (x : ℝ) : 0 ≤ farT y x := by
  unfold farT
  have := cab_pos hy
  positivity

theorem up_mean (h : sharpPacket v Φ y r) (v₀ : 0 ≤ v) (hv : v < 2) (hk : v/(1-v/2) ≤ k) (hy : 4.2 ≤ y)
    (hr : r ≤ Real.exp β) (x₀ : 0 ≤ x) (hx : x ≤ y+1.65) (l₀ : 0 ≤ l) (l₁ : l ≤ 1)
    (S₀ : 0 ≤ S) (hS : (m+l)*hiA x-y*loB x ≤ S) (hq : q = 1-sig (β+y*x-y^2/2)) :
    post Φ x ≤ (1-q)*(Ax k y x+q*Gx k y S x)+k*hiA x*(q*qm m l q)+farT y x := by
  have k₀ : 0 ≤ k := le_trans (div_nonneg v₀ (by linarith only [hv])) hk
  have sg : shareAt β y x = 1-q := by rw [share_sig,hq];ring
  have q₀ : 0 ≤ q := by rw [hq];exact (sig_co _).le
  have q₁ : q ≤ 1 := by rw [hq];linarith only [sig_pos (β+y*x-y^2/2)]
  have s₀ : 0 ≤ 1-q := by linarith only [q₁]
  have y₀ : 0 ≤ y := by linarith only [hy]
  have hb := hiB_le (z:=y-x) (by linarith only [hx])
  have e := edge_up (β:=β) (s:=0) (S:=0) (l:=y) (H:=y) (f:=1-q) (e:=1-q) (a:=hiA x) (p:=max (loB x) 0) (n:=max (-loB x) 0)
    (c:=hiA (x-y)) (d:=hB (y-x)) h hv (by linarith only [hy]) le_rfl le_rfl le_rfl (by rw [zero_mul,add_zero];exact hr)
    le_rfl x₀ hx s₀ sg.ge sg.le le_rfl (le_max_right _ _) (le_max_right _ _)
    (by rw [sub_zero];exact le_of_eq (max_zero_sub_eq_self (loB x))) le_rfl ((le_max_right _ _).trans hb)
    (by
      have : max (y-x+0) (x-y) = |y-x| := by rw [add_zero,abs_eq_max_neg,neg_sub]
      rw [this];exact (le_max_left _ _).trans hb)
  rw [sub_zero] at e
  have a₀ : 0 ≤ hiA x := le_trans (by linarith only [x₀]) (le_max_left _ _)
  have t₀ := qm_range (m:=m) l₀ l₁ q₀ q₁
  have t₁ := qm_bern (m:=m) l₀ l₁ q₀
  have b : max (loB x) 0-max (-loB x) 0 = loB x := max_zero_sub_eq_self _
  have c₁ : max (hiA x+y*(1-q)*max (-loB x) 0-y*(1-q)*max (loB x) 0) 0 ≤ hiA x*qm m l q+(1-q)*S := by
    refine max_le ?_ (add_nonneg (mul_nonneg a₀ t₀.1) (mul_nonneg s₀ S₀))
    have : hiA x+y*(1-q)*max (-loB x) 0-y*(1-q)*max (loB x) 0 = hiA x-y*(1-q)*loB x := by linear_combination -y*(1-q)*b
    rw [this]
    linarith only [mul_le_mul_of_nonneg_left t₁ a₀,mul_le_mul_of_nonneg_left hS s₀]
  have c₂ : max (hiA (x-y)+y*(1-(1-q))*hB (y-x)) 0 ≤ hC (y-x)+q*(y*hB (y-x)+hD (y-x)) := by
    refine max_le ?_ (add_nonneg (hC_pos _).le (mul_nonneg q₀ (BD_pos hy _)))
    have := hiA_mix (y-x) q₀ q₁
    rw [neg_sub] at this
    linarith only [this]
  have p₀ := add_nonneg (mul_nonneg (add_nonneg (mul_nonneg a₀ t₀.1) (mul_nonneg s₀ S₀)) q₀)
    (mul_nonneg (add_nonneg (hC_pos (y-x)).le (mul_nonneg q₀ (BD_pos hy (y-x)))) s₀)
  have c₃ := mul_le_mul hk (add_le_add (mul_le_mul_of_nonneg_right c₁ (show 0 ≤ 1-(1-q) by linarith only [q₀])) (mul_le_mul_of_nonneg_right c₂ s₀))
    (by have := le_max_right (hiA x+y*(1-q)*max (-loB x) 0-y*(1-q)*max (loB x) 0) 0
        have := le_max_right (hiA (x-y)+y*(1-(1-q))*hB (y-x)) 0
        have : 0 ≤ 1-(1-q) := by linarith only [q₀]
        positivity) k₀
  unfold Ax Gx farT
  have c₄ : 4.2*(x-y-1.65) = 4.2*(x-y-1.65) := rfl
  refine e.trans (add_le_add ?_ le_rfl)
  refine (add_le_add_right c₃ _).trans (le_of_eq ?_)
  ring

theorem Ax_nonneg (k₀ : 0 ≤ k) (y₀ : 0 ≤ y) (x : ℝ) : 0 ≤ Ax k y x := add_nonneg y₀ (mul_nonneg k₀ (hC_pos _).le)
theorem Gx_nonneg (k₀ : 0 ≤ k) (hy : 4.2 ≤ y) (S₀ : 0 ≤ S) (x : ℝ) : 0 ≤ Gx k y S x := by
  refine mul_nonneg k₀ ?_
  linarith only [S₀,BD_pos hy (y-x)]
theorem Hx_nonneg (k₀ : 0 ≤ k) (x : ℝ) : 0 ≤ Hx k x := mul_nonneg k₀ (by linarith only [hA_low x])
theorem Sq_nonneg (hA : 0 ≤ A) (hG : 0 ≤ G) (hH : 0 ≤ H) (q₀ : 0 ≤ q) (q₁ : q ≤ 1) (hP : 0 ≤ P) : 0 ≤ Sq A G H q P := by
  have : 0 ≤ 1-q := sub_nonneg.mpr q₁
  unfold Sq
  positivity

/-- The square of the positive part. -/
theorem up_paid (h : sharpPacket v Φ y r) (v₀ : 0 ≤ v) (hv : v < 2) (hk : v/(1-v/2) ≤ k) (hy : 4.2 ≤ y)
    (hr : r ≤ Real.exp β) (x₀ : 0 ≤ x) (hx : x ≤ y+1.65) (l₀ : 0 ≤ l) (l₁ : l ≤ 1)
    (S₀ : 0 ≤ S) (hS : (m+l)*hiA x-y*loB x ≤ S) (hq : q = 1-sig (β+y*x-y^2/2)) :
    posPost Φ x ≤ Sq (Ax k y x) (Gx k y S x) (Hx k x) q (qm m l q)+(k*hiA x)^2+2*farT y x*(y+1/2+farT y x) := by
  have k₀ : 0 ≤ k := le_trans (div_nonneg v₀ (by linarith only [hv])) hk
  have q₀ : 0 ≤ q := by rw [hq];exact (sig_co _).le
  have q₁ : q ≤ 1 := by rw [hq];linarith only [sig_pos (β+y*x-y^2/2)]
  have s₀ : 0 ≤ 1-q := by linarith only [q₁]
  have y₀ : 0 ≤ y := by linarith only [hy]
  have a₀ : 0 ≤ hiA x := le_trans (by linarith only [x₀]) (le_max_left _ _)
  have m₁ := up_mean (m:=m) h v₀ hv hk hy hr x₀ hx l₀ l₁ S₀ hS hq
  have m₂ := edge_wide (s:=0) (l:=y) (H:=y) h (by linarith only [hy]) le_rfl le_rfl le_rfl x₀ hx
  rw [sub_zero] at m₂
  change _ ≤ y+1/2+farT y x at m₂
  have f₀ := farT_nonneg y₀ x
  have t₀ := qm_range (m:=m) l₀ l₁ q₀ q₁
  have V₀ : 0 ≤ (1-q)*(Ax k y x+q*Gx k y S x) :=
    mul_nonneg s₀ (add_nonneg (Ax_nonneg k₀ y₀ x) (mul_nonneg q₀ (Gx_nonneg k₀ hy S₀ x)))
  have w₀ : 0 ≤ q*qm m l q := mul_nonneg q₀ t₀.1
  have w₁ : q*qm m l q ≤ 1 := mul_le_one₀ q₁ t₀.1 t₀.2
  have ka : 0 ≤ k*hiA x := mul_nonneg k₀ a₀
  have kh : k*hiA x ≤ Hx k x := mul_le_mul_of_nonneg_left (hiA_le x) k₀
  unfold posPost Sq
  generalize (1-q)*(Ax k y x+q*Gx k y S x) = V at *
  generalize q*qm m l q = w at *
  generalize k*hiA x = a at *
  generalize Hx k x = H at *
  generalize farT y x = F at *
  generalize post Φ x = p at *
  have e₁ : (V+a*w)^2 ≤ V^2+2*V*(H*w)+a^2 := by
    have h₁ : a*w ≤ H*w := mul_le_mul_of_nonneg_right kh w₀
    have h₂ : (a*w)^2 ≤ a^2 := pow_le_pow_left₀ (mul_nonneg ka w₀) (mul_le_of_le_one_right ka w₁) 2
    linarith only [h₂,mul_le_mul_of_nonneg_left h₁ V₀]
  have E₀ : 0 ≤ V+a*w := add_nonneg V₀ (mul_nonneg ka w₀)
  have r₀ : 0 ≤ 2*F*(y+1/2+F) := by positivity
  rcases le_total p 0 with hp|hp
  · rw [max_eq_right hp]
    have := sq_nonneg (V+a*w)
    linarith only [this,e₁,r₀]
  rw [max_eq_left hp]
  rcases le_total p (V+a*w) with h₃|h₃
  · linarith only [pow_le_pow_left₀ hp h₃ 2,e₁,r₀]
  have h₄ : p^2-(V+a*w)^2 = (p-(V+a*w))*(p+(V+a*w)) := by ring
  have h₅ : (p-(V+a*w))*(p+(V+a*w)) ≤ F*(2*(y+1/2+F)) :=
    mul_le_mul (by linarith only [m₁]) (by linarith only [h₃,m₂]) (by linarith only [hp,E₀]) f₀
  linarith only [h₄,h₅,e₁]

end Wits.Gaussian.V14.R17
end
