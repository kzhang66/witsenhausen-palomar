/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.FinSite_T_M

@[expose] public section

/-! Final assembly of one panel, part 2: the sums at the cut ends over the whole mesh.
`priceVal_ok`: `Σ_j priceV * speed` from the segment totals; rows of segments that do not observe the
cut end are covered by `RowGood.farPrice`.
`gradVal_ok`: `Σ_j gradV`; rows of segments that do not observe the cut end are covered by
`RowGood.farGrad` (64 units per row). -/
namespace W19
open Finset
set_option autoImplicit false

variable {P : Panel} {M : Marks P.S.L} {D : Data} {Y J : ℤ → ℝ}

theorem idxOf_get' {α : Type*} [BEq α] [LawfulBEq α] : ∀ {l : List α} {a : α}, a ∈ l →
    l[l.idxOf a]? = some a
  | [],a,h => by simp at h
  | b::l,a,h => by
    rw [List.idxOf_cons]
    cases hb : (b == a)
    · have ha : a ∈ l := by
        rcases List.mem_cons.mp h with h' | h'
        · rw [h',beq_self_eq_true] at hb
          exact absurd hb.symm Bool.false_ne_true
        · exact h'
      simpa using idxOf_get' ha
    · simp only [cond_true,List.getElem?_cons_zero]
      rw [eq_of_beq hb]; grind

/-- Cut end `(f,e)`, column `c`: the summand of the price sum. -/
noncomputable def priceTerm (P : Panel) (D : Data) (Y J : ℤ → ℝ) (f : ℕ) (e : Bool) (c : ℕ) (j : ℤ) : ℝ :=
  priceV D (Y j) f e*sP P D Y J j c (endAt f e)

/-- The column sums of cut end `(f,e)` in the total of a segment. -/
def endEntry (A : Total) (g : Seg) (f : ℕ) (e : Bool) : List Q × Q :=
  A.ends.getD (g.obs.idxOf (f,e)) ([],zeroQ)

/-- Over all segments: the summed price sums of column `c` where `(f,e)` is observed, and the
number of rows where it is not. -/
def priceAcc (f : ℕ) (e : Bool) (c : ℕ) : List Seg → List Total → Q × ℕ
  | [],_ => (zeroQ,0)
  | _::_,[] => (zeroQ,0)
  | g::l,A::T =>
    let r := priceAcc f e c l T
    bif g.obs.contains (f,e) then (((endEntry A g f e).1.getD c zeroQ).add r.1,r.2)
    else (r.1,g.n+r.2)

/-- Over all segments: the summed slope sums of `(f,e)`, and `64` units per row not observed
(`RowGood.farGrad`). -/
def gradAcc (f : ℕ) (e : Bool) : List Seg → List Total → Q × ℕ
  | [],_ => (zeroQ,0)
  | _::_,[] => (zeroQ,0)
  | g::l,A::T =>
    let r := gradAcc f e l T
    bif g.obs.contains (f,e) then ((endEntry A g f e).2.add r.1,r.2)
    else (r.1,64*g.n+r.2)

theorem sum_unit {n : ℕ} {t : ℕ → ℝ} (h : ∀ k < n, |t k| * 2^56 ≤ 1) :
    |∑ k ∈ range n, t k| * 2^56 ≤ n := by
  have hp : (0:ℝ) < 2^56 := by positivity
  calc _ ≤ (∑ k ∈ range n, |t k|)*2^56 := mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) hp.le
    _ = ∑ k ∈ range n, |t k| *2^56 := sum_mul _ _ _
    _ ≤ ∑ k ∈ range n, (1:ℝ) := sum_le_sum fun k hk => h k (mem_range.mp hk)
    _ = n := by simp

theorem sum_units {n u : ℕ} {t : ℕ → ℝ} (h : ∀ k < n, |t k| * 2^56 ≤ u) :
    |∑ k ∈ range n, t k| * 2^56 ≤ ((u*n:ℕ):ℝ) := by
  have hp : (0:ℝ) < 2^56 := by positivity
  calc _ ≤ (∑ k ∈ range n, |t k|)*2^56 := mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) hp.le
    _ = ∑ k ∈ range n, |t k| *2^56 := sum_mul _ _ _
    _ ≤ ∑ k ∈ range n, (u:ℝ) := sum_le_sum fun k hk => h k (mem_range.mp hk)
    _ = ((u*n:ℕ):ℝ) := by simp [mul_comm]

theorem far_add {a b : ℝ} {n m : ℕ} (ha : |a| * 2^56 ≤ n) (hb : |b| * 2^56 ≤ m) :
    |a+b| * 2^56 ≤ ((n+m:ℕ):ℝ) := by
  have hp : (0:ℝ) < 2^56 := by positivity
  have h := mul_le_mul_of_nonneg_right (abs_add_le a b) hp.le
  push_cast
  linarith

theorem not_mem_of {α : Type*} [BEq α] [LawfulBEq α] {l : List α} {a : α} (h : l.contains a = false) :
    a ∉ l := fun h' => by
  rw [List.contains_iff_mem.mpr h'] at h
  exact Bool.false_ne_true h.symm

theorem priceAcc_ok (hP : PanelOK P M D) {c₀ c : ℕ} (hc₀ : c₀ < P.U) (hc : c < P.U) (e : Bool) :
    ∀ (l : List Seg) (T : List Total), SegsOK P M D Y J l T →
    ∃ x far : ℝ, Mem P.S M 56 x (priceAcc (cutAt P c₀) e c l T).1 ∧
      |far| * 2^56 ≤ (priceAcc (cutAt P c₀) e c l T).2 ∧
      (l.map fun g => ∑ k ∈ range g.n, priceTerm P D Y J (cutAt P c₀) e c (g.j0+(k:ℤ))).sum = x+far
  | [],[],_ => ⟨0,0,by simpa [priceAcc] using zeroQ_ok P.S M 56,by simp [priceAcc],by simp⟩
  | g::l,A::T,hS => by
    obtain ⟨⟨hT,hR⟩,hS'⟩ := hS
    obtain ⟨x',far',h₁,h₂,h₃⟩ := priceAcc_ok hP hc₀ hc e l T hS'
    cases hcon : g.obs.contains (cutAt P c₀,e)
    · have ee : priceAcc (cutAt P c₀) e c (g::l) (A::T) = ((priceAcc (cutAt P c₀) e c l T).1,
          g.n+(priceAcc (cutAt P c₀) e c l T).2) := by simp only [priceAcc,hcon,cond_false]
      have hfar : ∀ k < g.n, |priceTerm P D Y J (cutAt P c₀) e c (g.j0+(k:ℤ))| * 2^56 ≤ 1 :=
        fun k hk => (hR k hk).farPrice c₀ hc₀ e (not_mem_of hcon) c hc
      refine ⟨x',(∑ k ∈ range g.n, priceTerm P D Y J (cutAt P c₀) e c (g.j0+(k:ℤ)))+far',?_,?_,?_⟩
      · rw [ee]; exact h₁
      · rw [ee]; exact far_add (sum_unit hfar) h₂
      · rw [List.map_cons,List.sum_cons,h₃]; ring
    · have ee : priceAcc (cutAt P c₀) e c (g::l) (A::T) =
          (((endEntry A g (cutAt P c₀) e).1.getD c zeroQ).add (priceAcc (cutAt P c₀) e c l T).1,
          (priceAcc (cutAt P c₀) e c l T).2) := by simp only [priceAcc,hcon,cond_true]
      have hmem : (cutAt P c₀,e) ∈ g.obs := List.contains_iff_mem.mp hcon
      have ha := List.idxOf_lt_length_of_mem hmem
      have hga := idxOf_get' hmem
      have h₄ := (((hT.ends.getD ha ([],zeroQ)) _ hga).1).getD hc zeroQ
      refine ⟨(∑ k ∈ range g.n, priceTerm P D Y J (cutAt P c₀) e c (g.j0+(k:ℤ)))+x',far',?_,?_,?_⟩
      · rw [ee]; exact h₄.add h₁
      · rw [ee]; exact h₂
      · rw [List.map_cons,List.sum_cons,h₃]
        ring
  | [],_::_,hS => absurd hS id
  | _::_,[],hS => absurd hS id

/-- Rows where a cut end is not observed: one unit per row of the slope sum (not in `RowGood`). -/
theorem gradAcc_ok {c₀ : ℕ} (hc₀ : c₀ < P.U) (e : Bool) :
    ∀ (l : List Seg) (T : List Total), SegsOK P M D Y J l T →
    ∃ x far : ℝ, Mem P.S M 56 x (gradAcc (cutAt P c₀) e l T).1 ∧
      |far| * 2^56 ≤ (gradAcc (cutAt P c₀) e l T).2 ∧
      (l.map fun g => ∑ k ∈ range g.n, gradV D (Y (g.j0+(k:ℤ))) (J (g.j0+(k:ℤ))) (cutAt P c₀) e).sum =
        x+far
  | [],[],_ => ⟨0,0,by simpa [gradAcc] using zeroQ_ok P.S M 56,by simp [gradAcc],by simp⟩
  | g::l,A::T,hS => by
    obtain ⟨⟨hT,hR⟩,hS'⟩ := hS
    obtain ⟨x',far',h₁,h₂,h₃⟩ := gradAcc_ok hc₀ e l T hS'
    cases hcon : g.obs.contains (cutAt P c₀,e)
    · have ee : gradAcc (cutAt P c₀) e (g::l) (A::T) = ((gradAcc (cutAt P c₀) e l T).1,
          64*g.n+(gradAcc (cutAt P c₀) e l T).2) := by simp only [gradAcc,hcon,cond_false]
      have hfar : ∀ k < g.n, |gradV D (Y (g.j0+(k:ℤ))) (J (g.j0+(k:ℤ))) (cutAt P c₀) e| * 2^56 ≤
          ((64:ℕ):ℝ) := fun k hk => by
        have := (hR k hk).farGrad c₀ hc₀ e (not_mem_of hcon)
        push_cast
        exact this
      refine ⟨x',(∑ k ∈ range g.n, gradV D (Y (g.j0+(k:ℤ))) (J (g.j0+(k:ℤ))) (cutAt P c₀) e)+far',
        ?_,?_,?_⟩
      · rw [ee]; exact h₁
      · rw [ee]; exact far_add (sum_units hfar) h₂
      · rw [List.map_cons,List.sum_cons,h₃]; ring
    · have ee : gradAcc (cutAt P c₀) e (g::l) (A::T) =
          ((endEntry A g (cutAt P c₀) e).2.add (gradAcc (cutAt P c₀) e l T).1,
          (gradAcc (cutAt P c₀) e l T).2) := by simp only [gradAcc,hcon,cond_true]
      have hmem : (cutAt P c₀,e) ∈ g.obs := List.contains_iff_mem.mp hcon
      have ha := List.idxOf_lt_length_of_mem hmem
      have hga := idxOf_get' hmem
      have h₄ := ((hT.ends.getD ha ([],zeroQ)) _ hga).2
      refine ⟨(∑ k ∈ range g.n, gradV D (Y (g.j0+(k:ℤ))) (J (g.j0+(k:ℤ))) (cutAt P c₀) e)+x',far',
        ?_,?_,?_⟩
      · rw [ee]; exact h₄.add h₁
      · rw [ee]; exact h₂
      · rw [List.map_cons,List.sum_cons,h₃]
        ring
  | [],_::_,hS => absurd hS id
  | _::_,[],hS => absurd hS id

/-- A sum and a part below `n` units: one pack. -/
theorem Mem.far {S : Shape} {M : Marks S.L} {x far : ℝ} {A : Q} {n : ℕ} (h : Mem S M 56 x A)
    (hf : |far| * 2^56 ≤ n) : Mem S M 56 (x+far) (A.pad n) := by
  refine h.weaken ?_
  have hp : (0:ℝ) < 2^56 := by positivity
  rw [show (x+far)*2^56-x*2^56 = far*2^56 by ring,abs_mul,abs_of_pos hp]
  exact hf

theorem priceVal_ok (hP : PanelOK P M D) {l : List Seg} {T : List Total} (hS : SegsOK P M D Y J l T)
    (H : ℕ) (hch : chainOK (-(57*H)) l (57*H+1) = true) {c₀ c : ℕ} (hc₀ : c₀ < P.U) (hc : c < P.U)
    (e : Bool) : Mem P.S M 56 (∑ j ∈ Finset.Icc (-(57*H):ℤ) (57*H), priceTerm P D Y J (cutAt P c₀) e c j)
      ((priceAcc (cutAt P c₀) e c l T).1.pad (priceAcc (cutAt P c₀) e c l T).2) := by
  rw [mesh_segs H _ l hch]
  obtain ⟨x,far,h₁,h₂,h₃⟩ := priceAcc_ok hP hc₀ hc e l T hS
  rw [h₃]
  exact h₁.far h₂

theorem gradVal_ok {l : List Seg} {T : List Total} (hS : SegsOK P M D Y J l T)
    (H : ℕ) (hch : chainOK (-(57*H)) l (57*H+1) = true) {c₀ : ℕ} (hc₀ : c₀ < P.U) (e : Bool) :
    Mem P.S M 56 (∑ j ∈ Finset.Icc (-(57*H):ℤ) (57*H), gradV D (Y j) (J j) (cutAt P c₀) e)
      ((gradAcc (cutAt P c₀) e l T).1.pad (gradAcc (cutAt P c₀) e l T).2) := by
  rw [mesh_segs H (fun j => gradV D (Y j) (J j) (cutAt P c₀) e) l hch]
  obtain ⟨x,far,h₁,h₂,h₃⟩ := gradAcc_ok hc₀ e l T hS
  rw [h₃]
  exact h₁.far h₂

end W19
