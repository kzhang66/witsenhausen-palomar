/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracBoundApply
public import WitsBenchmark.PracBoundOffset

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Probe
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
open Real (exp)
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p q : P} {f g : B} {F G : Q}

def need (n : ℕ) (L d : ℝ) : ℝ :=
  match n with
  | 1 => 50*d/9
  | 2 => 3
  | 3 => 5*d
  | _ => L

theorem q_line (v : Data) (n s : ℕ) :
    ev x z (line v n s) = need n (num s) (disp v x) := by
  match n with
  | 0 => exact q_val s
  | 1 =>
    rw [line,ev_div,q_mul,ev_const,q_arg,need]
    norm_num
  | 2 => rw [line,ev_const,need];norm_num
  | 3 => rw [line,q_mul,ev_const,q_arg,need];norm_num
  | k+4 => exact q_val s

theorem offset_check {v : Data} {r s : ℕ}
    (hw : Window v x) (hd : 0 < disp v x) (hm' : mass v ∈ Icc (0:ℝ) 1)
    (hs : pos (fastShift v r (line v n s)) = true)
    (hf : ∀ z, minA v ≤ shiftDen (disp v x) (mass v) ((1-mass v)/disp v x) (param v) (slope v) z) :
    ∃ I, offsetTest (disp v x) (mass v) (param v) (slope v) I ∧
      need n (num s) (disp v x) < shiftedFloor (num r) (disp v x) (mass v) (param v) I := by
  let d := disp v x
  let V := 1.04*d*(1+mass v)-(param v+(1-mass v)/d)*num r-0.08*need n (num s) d
  have hm : Measurable (shiftDen d (mass v) ((1-mass v)/d) (param v) (slope v)) := by
    unfold shiftDen likelihood
    fun_prop
  have hn : Measurable (offsetNum d (mass v) (slope v)) := by
    unfold offsetNum likelihood
    fun_prop
  dsimp only [fastShift] at hs
  have h := from_kernel (V:=V) (α:=d) (rev:=false) hw hd hm hn hf
    (fun z => by rw [q_mul,q_arg,q_val]; rfl)
    (by
      simp only [q_line,q_sqr,q_arg,q_add,q_mul,q_sub,q_unity,q_val]
      unfold V d param minA mass num
      norm_num
      field_simp
      ring)
    (fun z => by
      simp only [q_add,q_arg,ev_var,q_unity,q_mul,q_val,q_sub]
      unfold mu shiftDen d param slope mass num
      simp only [Bool.false_eq_true,if_false]
      field_simp
      ring)
    (fun z => by
      simp only [q_add,ev_var,q_neg,q_mul,q_val,q_arg,q_sub,q_unity]
      unfold mu offsetNum d slope mass num
      simp only [Bool.false_eq_true,if_false]
      ring) hs
  obtain ⟨I,hi,hlt⟩ := h
  refine ⟨I,⟨hw.param_pos.le,hm',hi⟩,?_⟩
  unfold V d at hlt
  unfold shiftedFloor
  rw [← sub_lt_iff_lt_add',lt_div_iff₀ (by norm_num)]
  linarith only [hlt]

end Wits.Gaussian.Local.Low.Probe
