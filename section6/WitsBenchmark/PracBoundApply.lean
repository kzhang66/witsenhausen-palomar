/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracBoundIntegral

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Probe
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
open Real (exp)
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p q : P} {f g : B} {F G : Q}

variable {v : Data} {rev : Bool} {α V : ℝ}
theorem from_kernel {C D T U G H : Q} {A N : ℝ → ℝ}
    (hw : Window v x) (ha : 0 < α) (hm : Measurable A) (hn : Measurable N)
    (hf : ∀ z, minA v ≤ A z)
    (hc : ∀ z, ev x z C = α*minA v) (hd : ev x 0 D = α^2*minA v*V)
    (he : ∀ z, ev x z T+ev x z G*likelihood (mu v rev x) z = α*A z)
    (hj : ∀ z, ev x z U+ev x z H*likelihood (mu v rev x) z = α*N z)
    (hs : pos (fastTotal v rev C T U G H D) = true) :
    ∃ I, SquareTest A N I ∧ I < V := by
  unfold fastTotal at hs
  dsimp only at hs
  obtain ⟨a,hi,hp⟩ := average_pos (v:=v) (rev:=rev) (D:=D)
    (F:=coeff0 (marker v) C T U) (G:=coeff1 (marker v) C T U G H)
    hw (nonnegative2 (marker v) G H x) hs
  rw [hd] at hp
  apply test_from_below ha hw.pos hf hm hn hi hp
  intro z
  unfold integrand
  simp only [coeff0,coeff1,coeff2,q_sub,q_mul,q_dbl,q_sqr,hc]
  exact scalar_test _ _ _ _ _ _ _ _ α hw.pos (hf z) (he z) (hj z)

theorem curve_check {v : Data} {r s : ℕ}
    (hw : Window v x) (hs : pos (fastCurve v r s) = true)
    (hf : ∀ z, minA v ≤ curveDen (disp v x) (param v) (slope v) z) :
    ∃ I, SquareTest (curveDen (disp v x) (param v) (slope v))
      (curveNum (disp v x) (param v) (slope v)) I ∧
      0.0316 ≤ curvedFloor (num r) (num s) (disp v x) (param v) (slope v) I := by
  let d := disp v x
  let V := 1+param v*(d^2-num r)-0.08*slope v*(num s-d)-0.0316
  have hm : Measurable (curveDen d (param v) (slope v)) := by
    unfold curveDen likelihood
    fun_prop
  have hn : Measurable (curveNum d (param v) (slope v)) := by
    unfold curveNum likelihood
    fun_prop
  dsimp only [fastCurve] at hs
  have h := from_kernel (V:=V) (α:=1) (rev:=true) hw (by norm_num) hm hn hf
    (fun z => by rw [q_val,one_mul]; rfl)
    (by
      simp only [q_mul,q_sub,q_add,q_unity,q_val,q_sqr,q_arg]
      unfold minA V d param slope num
      norm_num)
    (fun z => by
      simp only [q_add,ev_div,q_sub,q_sqr,ev_var,q_unity,q_mul,q_val]
      unfold mu curveDen d param slope num
      norm_num)
    (fun z => by
      simp only [q_add,ev_var,q_neg,q_mul,q_val,q_arg]
      unfold mu curveNum d slope param num
      norm_num
      ring) hs
  obtain ⟨I,hi,hlt⟩ := h
  refine ⟨I,hi,?_⟩
  unfold V d at hlt
  unfold curvedFloor
  linarith only [hlt]

end Wits.Gaussian.Local.Low.Probe
