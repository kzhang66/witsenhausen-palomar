/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.FinCuts

@[expose] public section

/-! `cutCellOK` / `cut_ok` with `Shape.tidy` applied to the jump pack and to the slope packs
before their deviation and size are read. -/
namespace W19
open Finset
set_option autoImplicit false
variable {P : Panel} {M : Marks P.S.L} {D : Data} {Y J : ℤ → ℝ}

/-- `cutCellOK` with the digit norms recounted (`Shape.tidy`) before the deviation and the sizes are read. The test of entry `(i,j)`: `X` encloses the signal offset at the cut of row `i`, `L₀`, `L₁` the
lift entries of column `j` at the two cells of the cut, `lam` the scale of column `j`, `wlo`, `whi`
bounds of the row weight, `RL` the recorded entry. -/
def cutCellOKT (P : Panel) (l : List Seg) (T : List Total) (i j : ℕ) (X : Q) (L₀ L₁ : ℤ)
    (lam wlo whi : ℕ) (RL : ℤ) : Bool :=
  let f := cutAt P i
  let h := hitN P i j
  let JQ := P.S.tidy ((cpQ P l T f false j X L₀ h).sub (cpQ P l T f true j X L₁ h))
  decide (i < P.U ∧ j < P.U ∧ 0 < lam) &&
    cutOK Dk (i == j) h lam JQ.a JQ.dev (P.S.tidy (csQ P l T f false X)).mag (P.S.tidy (csQ P l T f true X)).mag wlo whi RL

theorem cut_okT (hP : PanelOK P M D) {l : List Seg} {T : List Total} (hS : SegsOK P M D Y J l T)
    (hch : chainOK (-(57*P.H)) l (57*P.H+1) = true) (hH : 0 < P.H) {i j : ℕ} {x : ℝ} {X : Q}
    (hX : Mem P.S M 56 x X) {L₀ L₁ : ℤ} {lam wlo whi : ℕ} {RL : ℤ} {d₀ d₁ w : ℝ}
    (hd₀ : |d₀| ≤ 0.06) (hd₁ : |d₁| ≤ 0.06) (hw₁ : (wlo:ℝ)/2^36 ≤ w) (hw₂ : w ≤ (whi:ℝ)/2^36)
    (hc : cutCellOKT P l T i j X L₀ L₁ lam wlo whi RL = true) :
    let f := cutAt P i
    let h := hitN P i j
    let G := cutP P D Y J f false j x ((L₀:ℝ)/Dk) h-cutP P D Y J f true j x ((L₁:ℝ)/Dk) h+
      h*(cutS P D Y J f false x*d₀-cutS P D Y J f true x*d₁)
    if i = j then (RL:ℝ)/2^36 ≤ w*(G/((lam:ℝ)/Dk)) -
        |w| *(2*6e-7+|(h:ℝ)/((lam:ℝ)/Dk)| *(6e-7*|d₀|+6e-7*|d₁|))
      else |w*(G/((lam:ℝ)/Dk))| +
        |w| *(2*6e-7+|(h:ℝ)/((lam:ℝ)/Dk)| *(6e-7*|d₀|+6e-7*|d₁|)) ≤ (RL:ℝ)/2^36 := by
  intro f h G
  unfold cutCellOKT at hc
  rw [Bool.and_eq_true] at hc
  obtain ⟨hc₁,hc₂⟩ := hc
  obtain ⟨hi,hj,hl⟩ := of_decide_eq_true hc₁
  have hS' := hP.fits
  have hR : ∀ s, Mem P.S M 56 (0.04*(D.v f s+x)) (riseQ P f s X) := fun s => by
    have := ((hP.endv i hi s).add hX).near56 hS' k004_ok
    rw [mul_comm] at this
    exact this
  have hp : ∀ s (L : ℤ), Mem P.S M 56 (cutP P D Y J f s j x ((L:ℝ)/Dk) h) (cpQ P l T f s j X L h) :=
    fun s L => ((hR s).near56 hS' (kA_ok L h)).sub
      ((priceVal_ok hP hS P.H hch hi hj s).near56 hS' (kInv_ok hH))
  have hs : ∀ s, Mem P.S M 56 (cutS P D Y J f s x) (P.S.tidy (csQ P l T f s X)) :=
    fun s => Mem.tidy hS' <| (hR s).add ((gradVal_ok hS P.H hch hi s).near56 hS' (kInv_ok hH))
  have hJ := (Mem.tidy hS' ((hp false L₀).sub (hp true L₁))).dev
  have hm : ∀ s, |cutS P D Y J f s x| * 2^56 ≤ ((P.S.tidy (csQ P l T f s X)).mag:ℝ) := fun s => by
    have := (hs s).mag
    rwa [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^56)] at this
  have hc := cut_entry Dk_pos' hJ (hm false) (hm true) hd₀ hd₁ hw₁ hw₂ hl (i == j) hc₂
  by_cases hij : i = j
  · rw [if_pos hij]
    have : (i == j) = true := beq_iff_eq.mpr hij
    rw [this,if_pos rfl] at hc
    exact hc
  · rw [if_neg hij]
    have : (i == j) = false := beq_eq_false_iff_ne.mpr hij
    rw [this] at hc
    exact hc

end W19
