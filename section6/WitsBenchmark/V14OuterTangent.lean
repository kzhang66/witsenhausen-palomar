/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterStart

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit

def zaxis : Axis := ⟨101,100,10⟩

def grad (t z : ℝ) (k : ℕ) : Polynomial → ℝ
  | [] => 0
  | c::C => k*aux k z*curve c t + grad t z (k+1) C

def fee (k : ℕ) : Polynomial → ℕ
  | [] => 0
  | c::C => k*k*zaxis.weight k*summed phaseB Int.natAbs 0 c + fee (k+1) C

theorem diff (t z : ℝ) (k : ℕ) (C : Polynomial) :
    HasDerivAt (fun y => evaluate y (evaluate t ordinate 0) k C) (grad t z k C) z := by
  induction C generalizing k with
  | nil => exact hasDerivAt_const _ _
  | cons c C ih => exact ((cheb_derivative k z).mul_const (curve c t)).add (ih (k+1))

variable {t z : ℝ} {k : ℕ} {C : Polynomial}

theorem grad_bound (ht : |t| ≤ 1) (hz : |z| ≤ zaxis.value)
    (hc : ∀ c ∈ C, c.length ≤ 21) (hn : C.length+k ≤ 11) :
    |grad t z k C| ≤ (fee k C:ℝ)/((zaxis.scale*(phaseB.scale*scale):ℕ):ℝ) := by
  induction C generalizing k with
  | nil => simp [grad,fee]
  | cons c C ih =>
    simp only [List.length_cons] at hn
    rw [grad,fee,Nat.cast_add,add_div]
    apply (abs_add_le _ _).trans
    refine add_le_add ?_ (ih (fun x hx => hc x (List.mem_cons_of_mem _ hx)) (by omega))
    have ha : 1 ≤ zaxis.value := by norm_num [zaxis,Axis.value]
    have hi := Axis.bound (by decide : 0 < zaxis.d) ha (x:=zaxis.value)
      (by rw [abs_of_nonneg (zero_le_one.trans ha)]) (k:=k)
      (show k ≤ 10 by omega)
    rw [abs_of_nonneg (zero_le_one.trans (cheb_progress ha k).1)] at hi
    have hu := (aux_major ha hz k).trans (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg k))
    have hv : |curve c t| ≤ (summed phaseB Int.natAbs 0 c:ℝ)/((phaseB.scale*scale:ℕ):ℝ) :=
      evaluate_bound (by decide) (by norm_num [phaseB,Axis.value])
        (by simpa [phaseB,Axis.value] using ht) (fun x _ => ordinate_le x) (hc _ List.mem_cons_self)
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    apply (mul_le_mul (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg k))
      hv (abs_nonneg _) (by positivity)).trans_eq
    push_cast
    ring

def slopeCheck (C : Polynomial) :=
  C.tail.tail.length + 2 ≤ 11 ∧ (C.tail.tail.all (fun c => c.length ≤ 21)) = true ∧
  100*fee 2 C.tail.tail < zaxis.scale*(phaseB.scale*scale) ∧
  lower phaseB 7500 1350 (minus (C.tail.headD []) []) = true ∧
  lower phaseB 7500 (-1370) (minus [] (C.tail.headD [])) = true

instance (C : Polynomial) : Decidable (slopeCheck C) := by unfold slopeCheck;infer_instance

theorem grad_split (C : Polynomial) (t z : ℝ) :
    grad t z 0 C = curve (C.tail.headD []) t + grad t z 2 C.tail.tail := by
  have he : curve [] t = 0 := rfl
  cases C with
  | nil => simp [grad,he]
  | cons c C => cases C <;> simp [grad,aux,he]

theorem terminal_grad (alt : Bool) (ht : |t| ≤ 0.75) (hz : |z| ≤ zaxis.value) :
    grad t z 0 (terminal alt) ∈ Ioo (0.125:ℝ) 0.147 := by
  have hc : slopeCheck (terminal alt) := by cases alt <;> decide +kernel
  obtain ⟨hn,hh,hf,hl,hu⟩ := hc
  have h₁ := lower13 ht hl
  have h₂ := lower13 ht hu
  rw [show curve [] t = 0 from rfl] at h₁ h₂
  simp only [Int.cast_neg,Int.cast_ofNat] at h₁ h₂
  rw [List.all_eq_true] at hh
  have hm := grad_bound (by linarith : |t| ≤ 1) hz (fun x hx => of_decide_eq_true (hh x hx)) hn
  have h₃ : |grad t z 2 (terminal alt).tail.tail| < 0.01 := by
    refine hm.trans_lt ((div_lt_iff₀ (by norm_num [zaxis,phaseB,scale,Axis.scale])).mpr ?_)
    have hi := (Nat.cast_lt (α:=ℝ)).mpr hf
    rw [Nat.cast_mul,Nat.cast_ofNat] at hi
    linarith only [hi]
  rw [grad_split]
  constructor <;> linarith only [h₁,h₂,(abs_lt.mp h₃).1,(abs_lt.mp h₃).2]
end Debit

end Wits.Gaussian.V14.Outer
