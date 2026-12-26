/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.FinBulk

@[expose] public section

/-! Final assembly of one panel, part 6: one cut entry `(i,j)`.
Row `i` belongs to the cut `f = cutAt P i`, column `j` to the speed of `cutAt P j`; `h` is `1` when both
cuts agree. On side `s` the rise is `0.04 (D.v f s + x)` with `x` enclosed by `X` (the signal offset
`r - left` of the cut), the price is `rise (A_s - h) - Σ priceV speed / H`, the slope
`rise + Σ gradV / H`. -/
namespace W19
open Finset
set_option autoImplicit false

def k004 : ℤ := 184467440737095516   -- 0.04 * 2^62
def DkN : ℕ := 2^132*5^12
/-- `⌊2^62/H⌋` and `⌊(L/D - h) 2^62⌋`. -/
def kInv (H : ℕ) : ℤ := 2^62/(H:ℤ)
def kA (L : ℤ) (h : ℕ) : ℤ := (L-h*Dk)*2^62/(DkN:ℤ)

theorem k004_ok : |(0.04:ℝ)*2^62-k004| ≤ 1 := by
  rw [abs_le]
  norm_num [k004]

theorem Dk_eq : (Dk:ℝ) = (DkN:ℝ) := by
  unfold Dk DkN
  push_cast
  ring

theorem kInv_ok {H : ℕ} (hH : 0 < H) : |1/(H:ℝ)*2^62-kInv H| ≤ 1 := by
  have h := floor_div ((2:ℤ)^62) hH
  have e : (((2:ℤ)^62:ℤ):ℝ)/(H:ℝ) = 1/(H:ℝ)*2^62 := by
    push_cast
    ring
  rw [e] at h
  exact h

theorem kA_ok (L : ℤ) (h : ℕ) : |((L:ℝ)/Dk-h)*2^62-kA L h| ≤ 1 := by
  have hD : (0:ℕ) < DkN := by unfold DkN; positivity
  have h₁ := floor_div ((L-h*Dk)*2^62) hD
  have hD' : (0:ℝ) < Dk := Dk_pos
  have e : ((((L-h*Dk)*2^62:ℤ)):ℝ)/(DkN:ℝ) = ((L:ℝ)/Dk-h)*2^62 := by
    rw [←Dk_eq]
    push_cast
    field_simp
    ring
  rw [e] at h₁
  exact h₁

variable {P : Panel} {M : Marks P.S.L} {D : Data} {Y J : ℤ → ℝ}

/-- Enclosures of the rise, the price and the slope on side `s`. -/
def riseQ (P : Panel) (f : ℕ) (s : Bool) (X : Q) : Q := P.S.near k004 62 ((knotAt P f s).u.add X)
def cpQ (P : Panel) (l : List Seg) (T : List Total) (f : ℕ) (s : Bool) (j : ℕ) (X : Q) (L : ℤ)
    (h : ℕ) : Q :=
  (P.S.near (kA L h) 62 (riseQ P f s X)).sub
    (P.S.near (kInv P.H) 62 ((priceAcc f s j l T).1.pad (priceAcc f s j l T).2))
def csQ (P : Panel) (l : List Seg) (T : List Total) (f : ℕ) (s : Bool) (X : Q) : Q :=
  (riseQ P f s X).add (P.S.near (kInv P.H) 62 ((gradAcc f s l T).1.pad (gradAcc f s l T).2))

/-- The hit `h` of column `j` at the cut of row `i`. -/
def hitN (P : Panel) (i j : ℕ) : ℕ := if cutAt P j = cutAt P i then 1 else 0

/-- The test of entry `(i,j)`: `X` encloses the signal offset at the cut of row `i`, `L₀`, `L₁` the
lift entries of column `j` at the two cells of the cut, `lam` the scale of column `j`, `wlo`, `whi`
bounds of the row weight, `RL` the recorded entry. -/
def cutCellOK (P : Panel) (l : List Seg) (T : List Total) (i j : ℕ) (X : Q) (L₀ L₁ : ℤ)
    (lam wlo whi : ℕ) (RL : ℤ) : Bool :=
  let f := cutAt P i
  let h := hitN P i j
  let JQ := (cpQ P l T f false j X L₀ h).sub (cpQ P l T f true j X L₁ h)
  decide (i < P.U ∧ j < P.U ∧ 0 < lam) &&
    cutOK Dk (i == j) h lam JQ.a JQ.dev (csQ P l T f false X).mag (csQ P l T f true X).mag wlo whi RL

/-- The real price and slope of side `s` (`x` the signal offset, `A` the lift entry). -/
noncomputable def cutP (P : Panel) (D : Data) (Y J : ℤ → ℝ) (f : ℕ) (s : Bool) (j : ℕ) (x A : ℝ)
    (h : ℕ) : ℝ :=
  0.04*(D.v f s+x)*(A-h)-(∑ k ∈ Finset.Icc (-(57*P.H):ℤ) (57*P.H), priceTerm P D Y J f s j k)*(1/P.H)
noncomputable def cutS (P : Panel) (D : Data) (Y J : ℤ → ℝ) (f : ℕ) (s : Bool) (x : ℝ) : ℝ :=
  0.04*(D.v f s+x)+(∑ k ∈ Finset.Icc (-(57*P.H):ℤ) (57*P.H), gradV D (Y k) (J k) f s)*(1/P.H)

theorem cut_ok (hP : PanelOK P M D) {l : List Seg} {T : List Total} (hS : SegsOK P M D Y J l T)
    (hch : chainOK (-(57*P.H)) l (57*P.H+1) = true) (hH : 0 < P.H) {i j : ℕ} {x : ℝ} {X : Q}
    (hX : Mem P.S M 56 x X) {L₀ L₁ : ℤ} {lam wlo whi : ℕ} {RL : ℤ} {d₀ d₁ w : ℝ}
    (hd₀ : |d₀| ≤ 0.06) (hd₁ : |d₁| ≤ 0.06) (hw₁ : (wlo:ℝ)/2^36 ≤ w) (hw₂ : w ≤ (whi:ℝ)/2^36)
    (hc : cutCellOK P l T i j X L₀ L₁ lam wlo whi RL = true) :
    let f := cutAt P i
    let h := hitN P i j
    let G := cutP P D Y J f false j x ((L₀:ℝ)/Dk) h-cutP P D Y J f true j x ((L₁:ℝ)/Dk) h+
      h*(cutS P D Y J f false x*d₀-cutS P D Y J f true x*d₁)
    if i = j then (RL:ℝ)/2^36 ≤ w*(G/((lam:ℝ)/Dk)) -
        |w| *(2*6e-7+|(h:ℝ)/((lam:ℝ)/Dk)| *(6e-7*|d₀|+6e-7*|d₁|))
      else |w*(G/((lam:ℝ)/Dk))| +
        |w| *(2*6e-7+|(h:ℝ)/((lam:ℝ)/Dk)| *(6e-7*|d₀|+6e-7*|d₁|)) ≤ (RL:ℝ)/2^36 := by
  intro f h G
  unfold cutCellOK at hc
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
  have hs : ∀ s, Mem P.S M 56 (cutS P D Y J f s x) (csQ P l T f s X) :=
    fun s => (hR s).add ((gradVal_ok hS P.H hch hi s).near56 hS' (kInv_ok hH))
  have hJ := ((hp false L₀).sub (hp true L₁)).dev
  have hm : ∀ s, |cutS P D Y J f s x| * 2^56 ≤ ((csQ P l T f s X).mag:ℝ) := fun s => by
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
