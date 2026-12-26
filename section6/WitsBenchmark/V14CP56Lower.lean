/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP47Roof
public import WitsBenchmark.V14SavingOuterTieEffort

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Rebate
open Parameters Local Local.Low TableBound Trace Packet Central
open Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 20000000
set_option maxRecDepth 62000
set_option Elab.async false
variable {p : Parameters} {i j t e : ℕ} {c : ℝ} {u v : F}

def Below (u v : F) : Prop := u.top*v.bot ≤ v.top*u.bot
instance (u v : F) : Decidable (Below u v) := by unfold Below;infer_instance

theorem values (h : Below u v) : u.val ≤ v.val := by
  unfold F.val
  rw [div_le_div_iff₀ (bottom_pos _) (bottom_pos _)]
  unfold Below at h
  exact_mod_cast h

theorem identity (p : Parameters) (x : ℝ) : rate p x * mass p x = 25 := by
  have h₁ := tpos p x
  have h₂ := density_pos p x
  unfold rate mass
  field_simp

def decay (i j : ℕ) := frac (loE (jump i j+1)) Acc.Q

theorem decay_le (h : i ≤ j) : (decay i j).val ≤ Real.exp (-difference i j) := by
  rw [decay,val_frac _ (by decide)]
  apply (exp_bounds _).1.trans
  apply Real.exp_le_exp.mpr
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [(jump_grid h).2]

def Cert (i j t e : ℕ) : Prop :=
  Below ((g t + k 25*g j)*hiH j) (k 25*common j) ∧
  Below (k 25*g e) (g t*loH i*decay i j)
instance (i j t e : ℕ) : Decidable (Cert i j t e) := by unfold Cert;infer_instance

theorem base (hp : p.σ=5) (hj : 0 < j)
    (h : Below ((g t + k 25*g j)*hiH j) (k 25*common j)) :
    pt t ≤ (25+(pt j)^2)*mass p (pt j)-25*pt j := by
  have he := values h
  rw [val_times,val_plus,val_times,val_k,val_times,val_k,common_value,Nat.cast_ofNat] at he
  have h₀ := mul_le_mul_of_nonneg_left (high_rate hp hj)
    (add_nonneg (nonneg (g t)) (mul_nonneg (show (0:ℝ) ≤ 25 by norm_num) (nonneg (g j))))
  have hv := h₀.trans he
  rw [val_g,val_g] at hv
  apply le_of_mul_le_mul_right _ (positive_rate p (pt j))
  have ha := congrArg (fun z : ℝ => (25+(pt j)^2)*z) (identity p (pt j))
  unfold pt at ha hv ⊢
  linarith only [hv,ha]

theorem right_floor (hp : p.σ=5) (hi : 0 < i) (h : i ≤ j) (hw : pt i+c=pt j)
    (hc : Cert i j t e) : pt e ≤ rightEffort p (pt i) c := by
  obtain ⟨ha,hb⟩ := hc
  have hv := values hb
  rw [val_times,val_times,val_times,val_k,Nat.cast_ofNat] at hv
  have h₁ := base hp (hi.trans_le h) ha
  have h₂ : (g t).val = pt t := val_g t
  have h₃ := mul_le_mul (h₂.le.trans h₁) (low_rate hp hi)
    (nonneg _) ((nonneg _).trans (h₂.le.trans h₁))
  have h₄ := hv.trans (mul_le_mul h₃ (decay_le h)
    (nonneg _) ((mul_nonneg (nonneg _) (nonneg _)).trans h₃))
  rw [charge_identity hp hw]
  have h₅ : (g e).val = pt e := val_g e
  rw [h₅] at h₄
  linarith only [h₄]

/-- Both halves of the source's quadratic effort use the correct endpoints.
    The nonnegative right half is not discarded. -/
theorem trunk_floor {r v d D m n : ℕ} (hp : p.σ=5) (hr : 0 < r)
    (hv : 0 < v) (hc : Cert v (v+D) m n) (hd : t ≤ d) :
    0.04*(pt n + (25+(pt r+pt d)^2 - (hiH r).val*(pt r+2*pt d)
      - (charge r (r+t)).val)) ≤ trunk p (pt r) (pt v) (pt d) (pt D) := by
  unfold trunk
  exact mul_le_mul_of_nonneg_left (add_le_add
    (right_floor hp hv (Nat.le_add_right v D) (sum_val v D).symm hc)
    (BackRoof.cone_lower hp hr hd)) (by norm_num)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Rebate
