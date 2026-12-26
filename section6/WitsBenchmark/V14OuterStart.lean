/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterLocal13Rates
public import WitsBenchmark.V14OuterDrift_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit
open Local13

def collapse (alt : Bool) : Polynomial → List ℤ
  | [] => []
  | c::C => minus c (if alt then collapse alt C else minus [] (collapse alt C))

def anchor (alt : Bool) := if alt then (-1:ℝ) else 1

theorem at_anchor (alt : Bool) (t : ℝ) (C : Polynomial) (k : ℕ) :
    evaluate (anchor alt) (evaluate t ordinate 0) k C =
      (anchor alt)^k * curve (collapse alt C) t := by
  have hc (i : ℕ) : cheb i (anchor alt) = anchor alt ^ i := by
    cases alt
    · simp [anchor,cheb_one]
    simp [anchor,cheb_mirror,cheb_one]
  have hz : curve [] t = 0 := rfl
  induction C generalizing k with
  | nil => simp [evaluate,collapse,hz]
  | cons c C ih =>
    rw [evaluate,collapse,curve_minus,hc,ih,pow_succ]
    change _ * curve c t + _ = _
    cases alt <;> simp only [Bool.false_eq_true,if_false,if_true,curve_minus,hz,anchor] <;> ring

theorem anchor_value (alt : Bool) (t : ℝ) (C : Polynomial) :
    trial C t (anchor alt) = curve (collapse alt C) t := by
  rw [trial,at_anchor,pow_zero,one_mul]

def terminal (alt : Bool) : Polynomial := cells (if alt then 12 else 0)
def start (alt : Bool) (θ : ℝ) := trial (terminal alt) (argument θ) (anchor alt)
def phase : ℝ := 3.29462462351828166

theorem start_speed (alt : Bool) {θ : ℝ} (h : |θ-phase| ≤ 0.003) :
    |deriv (start alt) θ| < 1.39 := by
  have hc : acceptable phaseB 250 1 1 39 (collapse alt (terminal alt)) = true := by
    cases alt <;> decide +kernel
  have ht : |argument θ| ≤ phaseB.value := by
    change |θ-3.29462462351828166| ≤ 0.003 at h
    rw [argument,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 0.004),
      div_le_iff₀ (by norm_num : (0:ℝ) < 0.004)]
    exact h.trans (by norm_num [phaseB,Axis.value])
  have hh := speed_limit (by decide) (by norm_num [phaseB,Axis.value]) ht (by decide) hc
  have he := physical_speed (rate θ) hh
  rw [show start alt = fun x => curve (collapse alt (terminal alt)) (argument x) from
    funext fun _ => anchor_value _ _ _]
  norm_num at he
  rw [abs_lt]
  constructor <;> linarith only [(abs_lt.mp he).1,(abs_lt.mp he).2]

theorem start_shift (alt : Bool) {θ : ℝ} (h : |θ-phase| ≤ 0.003) :
    |start alt θ-start alt phase| ≤ 1.39*|θ-phase| := by
  have hp : phase ∈ Icc (phase-0.003) (phase+0.003) := ⟨by linarith,by linarith⟩
  have hθ : θ ∈ Icc (phase-0.003) (phase+0.003) :=
    ⟨by linarith only [(abs_le.mp h).1],by linarith only [(abs_le.mp h).2]⟩
  refine unit_drift hp hθ ?_ (fun x hx => start_speed alt (abs_le.mpr
    ⟨by linarith only [hx.1],by linarith only [hx.2]⟩))
  rw [show start alt = fun x => curve (collapse alt (terminal alt)) (argument x) from
    funext fun _ => anchor_value _ _ _]
  exact curve_diff _ rate

theorem start_values : -start false phase ∈ Icc (44.5916:ℝ) 44.5918 ∧
    start true phase ∈ Icc (44.5916:ℝ) 44.5918 := by
  let L := collapse false (terminal false)
  let R := collapse true (terminal true)
  have check : lower phaseB 0 445916 (minus [] L) = true ∧
      lower phaseB 0 (-445918) L = true ∧ lower phaseB 0 445916 R = true ∧
      lower phaseB 0 (-445918) (minus [] R) = true := by
    unfold L R
    decide +kernel
  have bound {C : List ℤ} {m : ℤ} (h : lower phaseB 0 m C = true) :
      (m:ℝ)/10000 < curve C 0 :=
    lower_curve (by decide) (by norm_num [phaseB,Axis.value]) (by norm_num [phaseB,Axis.value])
      (by norm_num) h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := check
  have h₅ := bound h₁
  have h₆ := bound h₂
  have h₇ := bound h₃
  have h₈ := bound h₄
  rw [curve_minus,show curve [] 0 = 0 from rfl] at h₅ h₈
  simp only [start,anchor_value,show argument phase = 0 by norm_num [argument,phase]]
  change -curve L 0 ∈ _ ∧ curve R 0 ∈ _
  norm_num at h₅ h₆ h₇ h₈
  constructor <;> constructor <;> linarith only [h₅,h₆,h₇,h₈]
end Debit

end Wits.Gaussian.V14.Outer
