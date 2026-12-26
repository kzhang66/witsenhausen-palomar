/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.W19BaseCell

@[expose] public section

/-! `PanelOK` for the real data of a table, from the kernel tests of the stored panel. -/
namespace W19
open Finset
set_option autoImplicit false

/-- Equality of the entries that `PanelOK` uses. -/
structure Data.Agree (D D' : Data) (n : ℕ) : Prop where
  C : D.C = D'.C
  W : ∀ i < D'.C, D.W i = D'.W i
  u : ∀ i < D'.C, D.u i = D'.u i
  U : ∀ i < D'.C, D.U i = D'.U i
  τ : ∀ i < D'.C, D.τ i = D'.τ i
  L : ∀ f, f+1 < D'.C → ∀ e, D.L f e = D'.L f e
  v : ∀ f, f+1 < D'.C → ∀ e, D.v f e = D'.v f e
  q : ∀ i < D'.C, ∀ c < n, D.q i c = D'.q i c
theorem PanelOK.congr {P : Panel} {M : Marks P.S.L} {D D' : Data} (h : PanelOK P M D)
    (a : D.Agree D' P.U) : PanelOK P M D' := by
  have hC := a.C
  have hβ : ∀ i < D'.C, D'.β i = D.β i := fun i hi => by
    funext k
    unfold Data.β
    rw [a.u i hi,a.U i hi]
  have hω : ∀ i < D'.C, D'.ω i = D.ω i := fun i hi => by
    funext k
    unfold Data.ω
    rw [hβ i hi,a.W i hi,a.τ i hi]
  refine ⟨h.fits,h.s56,h.len.trans hC,hC ▸ h.small,h.mt,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    have h₁ := h.cell i (hC ▸ hi)
    rwa [←hβ i hi,←hω i hi,a.U i hi,a.τ i hi] at h₁
  · intro i hi k
    rw [←a.W i hi]
    exact h.pos i (hC ▸ hi) k
  · intro i hi
    rw [←a.W i hi]
    exact h.top i (hC ▸ hi)
  · intro i hi k
    rw [←a.u i hi]
    exact h.node i (hC ▸ hi) k
  · intro i hi
    rw [←a.U i hi]
    exact h.centre i (hC ▸ hi)
  · exact fun i hi => h.reach i (hC ▸ hi)
  · exact fun c hc => hC ▸ h.cut c hc
  · intro c hc e
    rw [←a.L _ (hC ▸ h.cut c hc)]
    exact h.endL c hc e
  · intro c hc e
    rw [←a.v _ (hC ▸ h.cut c hc)]
    exact h.endv c hc e
  · intro c hc e
    rw [←a.v _ (hC ▸ h.cut c hc)]
    exact h.endb c hc e
  · intro c hc e
    rw [←a.L _ (hC ▸ h.cut c hc)]
    exact h.endt c hc e
  · intro i hi j hj c hc
    rw [←a.q i hi c hc,←a.q j hj c hc]
    exact h.diff i (hC ▸ hi) j (hC ▸ hj) c hc
  · intro i hi j hj c hc
    rw [←a.q i hi c hc,←a.q j hj c hc]
    exact h.size i (hC ▸ hi) j (hC ▸ hj) c hc

namespace Table
section real
variable (T : Table) (p : Point) (nu nw : ℕ → ℝ)
noncomputable section
/-- Real data of the cells of a table. -/
def dataR (U τ : ℕ → ℝ) : Data where
  C := T.m+1
  W i k := T.massR p nu nw i k
  u i k := T.nodeR p nu i k
  U := U
  τ := τ
  L f e := bif e then -0.02*T.leftR p (f+1)^2 else -0.02*T.rightR p f^2
  v f e := bif e then T.signalR p (f+1) (T.velR p (f+1)) (-1) else T.signalR p f (T.velR p (f+1)) 1
  q := T.liftR
/-- Level `i` of the logistic shift. -/
def levelR (i : ℕ) : ℝ := ∑ j ∈ range (T.n+2), (T.level i j:ℝ)/2^56*p.z j
end
end real

variable {S : Shape} {T : Table} {p : Point} {R : Ruler (T.n+2) S.L}

theorem lin_ok (hR : T.Axes S R) (hp : p.OK T) (f : ℕ → ℤ) :
    Mem S (marks R hp) 56 (∑ j ∈ range (T.n+2), (f j:ℝ)/2^56*p.z j) (T.lin S f) :=
  sumQ_ok _ fun j hj => axis_mem hR hp hj (by
    rw [div_mul_cancel₀ _ (by positivity : (2:ℝ)^56 ≠ 0)]
    simp)

theorem steps_ok (hR : T.Axes S R) (hp : p.OK T) (l : List (ℤ × Q)) (i : ℕ)
    (h : T.stepsOK S i l = true) :
    HasS S (marks R hp) (fun q => T.levelR p (i+q+1)-T.levelR p (i+q)) l := by
  induction l generalizing i with
  | nil => trivial
  | cons s l ih =>
    rw [stepsOK,Bool.and_eq_true] at h
    constructor
    · rw [←Q.same_eq h.1]
      have h₁ := lin_ok hR hp fun j => T.level (i+1) j-T.level i j
      have h₂ : ∑ j ∈ range (T.n+2), ((T.level (i+1) j-T.level i j:ℤ):ℝ)/2^56*p.z j =
          T.levelR p (i+1)-T.levelR p i := by
        unfold levelR
        rw [←sum_sub_distrib]
        refine sum_congr rfl fun j _ => ?_
        push_cast
        ring
      rw [h₂] at h₁
      exact h₁
    · have h₁ := ih (i+1) h.2
      have h₂ : (fun q => T.levelR p (i+(q+1)+1)-T.levelR p (i+(q+1))) =
          fun q => T.levelR p (i+1+q+1)-T.levelR p (i+1+q) := by
        funext q
        rw [show i+(q+1) = i+1+q by omega]
      change HasS S (marks R hp) (fun q => T.levelR p (i+(q+1)+1)-T.levelR p (i+(q+1))) l
      rw [h₂]
      exact h₁

/-- Content of the head test. -/
structure HeadFacts (T : Table) (P : Panel) : Prop where
  s56 : P.S.s = 56
  U : P.U = T.n
  len : P.cells.length = T.m+1
  small : T.m+1 ≤ 14
  mt : 1 ≤ P.MT
  cuts : ∀ k, (T.cutOf k).length ≤ T.deg
  cells : ∀ i, ∀ l ∈ T.cellOf i, l.length ≤ T.deg
  sel : ∀ c < T.n, cutAt P c = T.sel.getD c 0 ∧ cutAt P c < T.m
  diff : ∀ i < T.m+1, ∀ j < T.m+1, ∀ c < T.n,
    ((P.diff.getD i []).getD j []).getD c 0 = (T.liftOf j c-T.liftOf i c)*2^60/2^T.lexp ∧
      (T.liftOf j c-T.liftOf i c).natAbs ≤ 3*2^T.lexp
  base : T.lin P.S (T.level 0) = P.base
  steps : T.stepsOK P.S 0 P.steps = true

theorem getD_all {α : Type*} {l : List α} {d : α} {q : α → Prop} (h : ∀ x ∈ l, q x) (hd : q d) (i : ℕ) :
    q (l.getD i d) := by
  rw [List.getD_eq_getElem?_getD]
  rcases lt_or_ge i l.length with hi | hi
  · rw [List.getElem?_eq_getElem hi]
    exact h _ (List.getElem_mem hi)
  · rw [List.getElem?_eq_none hi]
    exact hd

theorem headOK_ok {P : Panel} (h : T.headOK P = true) : HeadFacts T P := by
  simp only [headOK,diffOK,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq,List.all_eq_true,List.mem_range,
    Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩,h₇⟩,h₈⟩,h₉⟩,h₁₀⟩,h₁₁⟩ := h
  refine ⟨h₁,h₂,h₃,h₄,h₅,?_,?_,h₈,?_,Q.same_eq h₁₀,h₁₁⟩
  · exact fun k => getD_all (q:=fun l : List ℤ => l.length ≤ T.deg) h₆ (Nat.zero_le _) k
  · exact fun i => getD_all (q:=fun p : List (List ℤ) => ∀ l ∈ p, l.length ≤ T.deg) h₇ (by simp) i
  · intro i hi j hj c hc
    have h := h₉ i hi j hj c hc
    exact ⟨sameZ_eq h.1,h.2⟩

/-- **Cell base data.** The kernel tests of the stored panel give `PanelOK` for the real data, for
every point of the parameter box; the centres of the cells come with the facts on each cell. -/
theorem panel_ok {P : Panel} {R : Ruler (T.n+2) P.S.L} (hS : P.S.Fits) (hR : T.Axes P.S R)
    (hp : p.OK T) {nu nw : ℕ → ℝ} (hN : Fam 48 T.nodes fun k N => NodeOK N (nu k) (nw k))
    (hw : ∀ k, 0 ≤ nw k) (hh : T.headOK P = true) (hc : ∀ i < T.m+1, T.cellOK P i = true) :
    ∃ U τ : ℕ → ℝ, PanelOK P (marks R hp) (T.dataR p nu nw U τ) ∧
      ∀ i < T.m+1, CellFacts T p nu nw P (marks R hp) i (U i) (τ i) := by
  have H := headOK_ok hh
  have key : ∀ i, ∃ U τ, i < T.m+1 → CellFacts T p nu nw P (marks R hp) i U τ := by
    intro i
    by_cases hi : i < T.m+1
    · obtain ⟨U,τ,h⟩ := cellOK_ok hS H.s56 hR hp hN hw (H.cuts i) (H.cuts (i+1)) (H.cells i) (hc i hi)
      exact ⟨U,τ,fun _ => h⟩
    · exact ⟨0,0,fun h => absurd h hi⟩
  choose U τ hU using key
  have hcut : ∀ c < P.U, cutAt P c+1 < T.m+1 := fun c hc => by
    have := (H.sel c (H.U ▸ hc)).2
    omega
  refine ⟨U,τ,?_,hU⟩
  constructor
  · exact hS
  · exact H.s56
  · exact H.len
  · exact H.small
  · exact H.mt
  · exact fun i hi => (hU i hi).cell
  · intro i hi k
    have h := (hU i hi).ord
    have h₁ : 0 ≤ T.rightR p i-T.leftR p i := by linarith
    have h₂ := hw k
    simp only [dataR,massR]
    positivity
  · exact fun i hi => (hU i hi).top
  · exact fun i hi => (hU i hi).node
  · exact fun i hi => (hU i hi).centre
  · exact fun i hi => (hU i hi).reach
  · exact hcut
  · intro c hc e
    cases e
    · exact (hU _ (lt_of_le_of_lt (Nat.le_succ _) (hcut c hc))).hiL
    · exact (hU _ (hcut c hc)).loL
  · intro c hc e
    cases e
    · exact (hU _ (lt_of_le_of_lt (Nat.le_succ _) (hcut c hc))).hiU
    · exact (hU _ (hcut c hc)).loU
  · intro c hc e
    cases e
    · exact (hU _ (lt_of_le_of_lt (Nat.le_succ _) (hcut c hc))).hiB
    · exact (hU _ (hcut c hc)).loB
  · intro c hc e
    cases e
    · exact (hU _ (lt_of_le_of_lt (Nat.le_succ _) (hcut c hc))).hiT
    · exact (hU _ (hcut c hc)).loT
  · intro i hi j hj c hc
    rw [(H.diff i hi j hj c (H.U ▸ hc)).1]
    have h₁ := floor_div ((T.liftOf j c-T.liftOf i c)*2^60) (N:=2^T.lexp) (by positivity)
    have h₂ : (((T.liftOf j c-T.liftOf i c)*2^60:ℤ):ℝ)/((2^T.lexp:ℕ):ℝ) =
        (T.liftR j c-T.liftR i c)*2^60 := by
      unfold liftR
      push_cast
      ring
    rw [h₂] at h₁
    exact_mod_cast h₁
  · intro i hi j hj c hc
    have h₁ := (H.diff i hi j hj c (H.U ▸ hc)).2
    have h₂ : |((T.liftOf j c-T.liftOf i c:ℤ):ℝ)| ≤ 3*2^T.lexp := by
      rw [←natAbs_real]
      exact_mod_cast h₁
    change |T.liftR j c-T.liftR i c| ≤ 3
    have h₃ : T.liftR j c-T.liftR i c = ((T.liftOf j c-T.liftOf i c:ℤ):ℝ)/2^T.lexp := by
      unfold liftR
      push_cast
      ring
    rw [h₃,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^T.lexp),div_le_iff₀ (by positivity)]
    exact h₂

/-- The shifted observations of the stored panel. -/
theorem shifted_rows {P : Panel} {R : Ruler (T.n+2) P.S.L} (hS : P.S.Fits) (hR : T.Axes P.S R)
    (hp : p.OK T) (hH : 0 < P.H) (hh : T.headOK P = true) :
    Rows P (marks R hp) (shiftY P (T.levelR p 0) fun i => T.levelR p (i+1)-T.levelR p i)
      (shiftJ P fun i => T.levelR p (i+1)-T.levelR p i) := by
  have H := headOK_ok hh
  refine rows_ok hS hH ?_ ?_
  · rw [←H.base]
    exact lin_ok hR hp (T.level 0)
  · have h := steps_ok hR hp P.steps 0 H.steps
    simpa using h
end Table
end W19
