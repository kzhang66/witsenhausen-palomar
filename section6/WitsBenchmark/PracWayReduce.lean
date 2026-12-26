/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracTraceTable
public import WitsBenchmark.PracPanel058_M
public import WitsBenchmark.PracBoundApply

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Probe
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
open Real (exp)
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p q : P} {f g : B} {F G : Q}

variable {v : Data}
def target (n : ℕ) (k p d : ℝ) := if n=0 then k*d else p

theorem way_near {r k s : ℕ} (hw : Window v x) (hn : n ≠ 2)
    (hs : pos (waySum v n r k s) = true)
    (hf : ∀ z, minA v ≤ shiftDen (disp v x) 1 0 (param v) (slope v) z) :
    ∃ I, SquareTest (shiftDen (disp v x) 1 0 (param v) (slope v)) (shiftNum (disp v x) 1 0 (slope v)) I ∧
      target n (num k) (num s) (disp v x) <
        firstTravel (disp v x) (slope v) 1.5 (param v) (num r) I := by
  let d := disp v x
  let V := 2*d-param v*num r + 0.08*(d+1.5*(1-slope v)-target n (num k) (num s) d)
  have hm : Measurable (shiftDen d 1 0 (param v) (slope v)) := by
    unfold shiftDen likelihood
    fun_prop
  have hN : Measurable (shiftNum d 1 0 (slope v)) := by
    unfold shiftNum likelihood
    fun_prop
  have hg : ev x 0 (if n=0 then val k*arg v else val s) = target n (num k) (num s) d := by
    unfold target
    split
    · rw [q_mul,q_val,q_arg];rfl
    rw [q_val];rfl
  simp only [waySum,if_neg hn] at hs
  have h := from_kernel (V:=V) (α:=1) (rev:=false) hw (by norm_num) hm hN hf
    (fun z => by rw [q_val,one_mul];rfl)
    (by
      simp only [q_mul,q_add,q_dbl,q_sub,hg,q_unity,q_val,q_arg]
      unfold V d param minA slope num
      norm_num)
    (fun z => by
      simp only [q_val,q_sub,q_mul,ev_var,q_arg]
      unfold mu shiftDen d param slope num
      simp only [Bool.false_eq_true,if_false]
      ring)
    (fun z => by
      simp only [q_add,ev_var,q_neg,q_mul,q_val,q_arg,q_sub,q_unity]
      unfold mu shiftNum d slope num
      simp only [Bool.false_eq_true,if_false]
      ring) hs
  obtain ⟨I,hi,hlt⟩ := h
  refine ⟨I,hi,?_⟩
  unfold V d at hlt
  unfold firstTravel
  rw [← sub_lt_iff_lt_add',lt_div_iff₀ (by norm_num)]
  linarith only [hlt]

theorem way_mid_raw {r s : ℕ} (hw : Window v x) (hd : 0 < disp v x)
    (hs : pos (fastTotal v false (val v.base) (val v.ell-val v.tilt*varZ)
      (arg v*(val v.ell-val v.tilt*varZ)+val v.tilt) unity (constQ 0)
      (val v.base*(val v.ell*sqr (arg v)+dbl (arg v*val v.tilt)-(val v.ell+unity)*val r+
        val 80000*(divideQ (sqr (arg v)) 1+val 1500000*(arg v-val v.tilt)-arg v*val s)))) = true)
    (hf : ∀ z, minA v ≤ effortDen (disp v x) (param v) (slope v) z) :
    ∃ I, SquareTest (effortDen (disp v x) (param v) (slope v)) (effortNum (disp v x) (param v) (slope v)) I ∧
      num s < secondTravel (disp v x) (slope v) 1.5 (param v) (num r) I := by
  let d := disp v x
  let V := param v*d^2+2*(d*slope v)-(param v+1)*num r +
    0.08*(d^2/2+1.5*(d-slope v)-d*num s)
  have hm : Measurable (effortDen d (param v) (slope v)) := by unfold effortDen likelihood;fun_prop
  have hn : Measurable (effortNum d (param v) (slope v)) := by unfold effortNum;fun_prop
  have h := from_kernel (V:=V) (α:=1) (rev:=false) hw (by norm_num) hm hn hf
    (fun z => by rw [q_val,one_mul];rfl)
    (by
      simp only [q_mul,q_add,q_dbl,q_sqr,q_sub,q_unity,q_val,q_arg,ev_div]
      unfold V d param minA slope num
      norm_num)
    (fun z => by
      simp only [q_val,q_sub,q_mul,ev_var,q_unity]
      unfold mu effortDen d param slope num
      simp only [Bool.false_eq_true,if_false]
      ring)
    (fun z => by
      simp only [q_add,ev_var,q_mul,q_val,q_arg,q_sub,ev_const]
      unfold effortNum d param slope num
      norm_num) hs
  obtain ⟨I,hi,hlt⟩ := h
  refine ⟨I,hi,?_⟩
  unfold V d at hlt
  unfold secondTravel
  rw [← sub_lt_iff_lt_add',lt_div_iff₀ (by positivity)]
  have hj : slope v / disp v x * disp v x = slope v := div_mul_cancel₀ _ hd.ne'
  linarith only [hlt,hj]

theorem way_mid {r k s : ℕ} (hw : Window v x) (hd : 0 < disp v x)
    (hs : pos (waySum v 2 r k s) = true)
    (hf : ∀ z, minA v ≤ effortDen (disp v x) (param v) (slope v) z) :
    ∃ I, SquareTest (effortDen (disp v x) (param v) (slope v)) (effortNum (disp v x) (param v) (slope v)) I ∧
      num s < secondTravel (disp v x) (slope v) 1.5 (param v) (num r) I := by
  have he : waySum v 2 r k s = fastTotal v false (val v.base) (val v.ell-val v.tilt*varZ)
      (arg v*(val v.ell-val v.tilt*varZ)+val v.tilt) unity (constQ 0)
      (val v.base*(val v.ell*sqr (arg v)+dbl (arg v*val v.tilt)-(val v.ell+unity)*val r+
        val 80000*(divideQ (sqr (arg v)) 1+val 1500000*(arg v-val v.tilt)-arg v*val s))) := by
    unfold waySum
    dsimp only
    rw [if_pos rfl]
  rw [he] at hs
  exact way_mid_raw (r:=r) (s:=s) hw hd hs hf

end Wits.Gaussian.Local.Low.Probe
