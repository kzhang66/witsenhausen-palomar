/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracMarkedVertex

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Marked
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Sites
variable {u c s : ℝ} {p : Parameters}

structure Band where
  span : ℤ
  other : ℕ
  i : ℤ
  j : ℤ
  A : ℕ
  B : ℕ
  U : ℕ
  V : ℕ
  lo : ℝ
  hi : ℝ

def Band.floor (W : Band) (n : ℤ) : ℝ :=
  if n ≤ W.i then W.A else if n=W.i+1 then W.B else if n=W.j then W.U
    else if W.j < n then W.V else 0

structure Valid (W : Band) : Prop where
  ok : W.i+1 < W.j
  non : goal ≤ W.other
  outside1 : goal ≤ W.A
  outside2 : goal ≤ W.V
  slope1 : (W.B:ℝ) ≤ W.A
  slope2 : (W.U:ℝ) ≤ W.V
  first : W.lo ≤ site (W.i+1)
  last : site W.j ≤ W.hi
  low : goal ≤ ramp W.i W.A W.B W.lo
  high : goal ≤ ramp W.j W.U W.V W.hi

variable {C : ℝ → ℝ} {W : Band}

theorem left_pair (hv : Valid W) (h : ∀ t ∈ Ico (0:ℝ) 1, W.floor (steps a z t) ≤ C t) :
    ExcludeLeft C a z W.i W.A W.B := by
  constructor
  · intro t ht
    have hh := h t ht
    constructor
    · intro he;simpa only [Band.floor,he,if_pos le_rfl] using hh
    intro he
    rw [Band.floor,he,if_neg (by omega : ¬ W.i+1 ≤ W.i),if_pos rfl] at hh
    exact hh
  intro t ht hl
  have hh := h t ht
  rw [Band.floor,if_pos hl] at hh
  exact hv.outside1.trans hh

theorem right_pair (hv : Valid W) (h : ∀ t ∈ Ico (0:ℝ) 1, W.floor (steps a z t) ≤ C t) :
    ExcludeRight C a z W.j W.U W.V := by
  have hh := hv.ok
  have hz (n : ℤ) (hn : W.j < n) : W.floor n = W.V := by
    unfold Band.floor;split_ifs <;> first | rfl | omega
  constructor
  · intro t ht
    have h1 := h t ht
    constructor
    · intro he
      rw [Band.floor,he,if_neg (by omega : ¬ W.j ≤ W.i),
        if_neg (by omega : W.j ≠ W.i+1),if_pos rfl] at h1
      exact h1
    intro he
    rw [hz _ (by omega)] at h1
    exact h1
  intro t ht hl
  have h1 := h t ht
  rw [hz _ (by omega)] at h1
  exact hv.outside2.trans h1

theorem from_band (hc : Budget C) (hv : Valid W)
    (h : ∀ t ∈ Ico (0:ℝ) 1, W.floor (steps a z t) ≤ C t) :
    z-a ∈ Ioo W.lo W.hi :=
  ⟨lower_from_mark hc (left_pair hv h) hv.first hv.slope1 hv.low,
    upper_from_mark hc (right_pair hv h) hv.last hv.slope2 hv.high⟩

end Wits.Gaussian.Local.Marked
