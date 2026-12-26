/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E19RunLit_T
public import WitsBenchmark.E19SiteSeg_T

@[expose] public section

/-! The accumulated entries of one window as kernel equalities: `siteAcc`, `priceAcc`, `gradAcc` with every
partial sum forced, compared with literals. The lists of segments and totals may be given in parts. -/
namespace W19.Cube
open Finset
set_option autoImplicit false
set_option Elab.async false

noncomputable def forceQ {α : Type} (l : List Q) (k : List Q → α) : α :=
  List.rec (motive := fun _ => (List Q → α) → α) (fun k => k []) (fun q _ ih k => q.fc fun q => ih fun t => k (q::t)) l k
theorem forceQ_eq {α : Type} (l : List Q) (k : List Q → α) : forceQ l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons q l ih =>
    show q.fc (fun q => forceQ l fun t => k (q::t)) = _
    rw [Q.fc_eq,ih]
noncomputable def addQ (A B : Q) : Q := ⟨addZ A.a B.a,addZ A.b B.b,addZ A.c B.c,Nat.add A.w B.w,Nat.add A.z B.z,Nat.add A.r B.r⟩
theorem addQ_eq (A B : Q) : addQ A B = A.add B := by
  unfold addQ
  simp only [addZ_eq]
  rfl

/-- `siteAcc` in passing style. -/
noncomputable def siteK {α : Type} (MT i c : ℕ) : List Seg → List Total → (List Q × ℕ × ℕ → α) → α
  | [],_,k => k (zeros (MT+1),0,0)
  | _::_,[],k => k (zeros (MT+1),0,0)
  | g::l,A::T,k => siteK MT i c l T fun r => match g.site.contains i with
    | true => forceQ (List.zipWith addQ (siteEntry A g i c).1 r.1) fun s =>
        sN (Nat.add (siteEntry A g i c).2 r.2.1) fun x => k (s,x,r.2.2)
    | false => sN (Nat.add g.n r.2.2) fun y => k (r.1,r.2.1,y)
theorem siteK_eq {α : Type} (MT i c : ℕ) : ∀ (l : List Seg) (T : List Total) (k : List Q × ℕ × ℕ → α),
    siteK MT i c l T k = k (siteAcc MT i c l T)
  | [],_,_ => rfl
  | _::_,[],_ => rfl
  | g::l,A::T,k => by
    rw [siteK,siteK_eq MT i c l T,siteAcc]
    have h : addQ = Q.add := funext fun A => funext fun B => addQ_eq A B
    cases g.site.contains i
    · exact sN_eq _ _
    · simp only [forceQ_eq,sN_eq,h]
      rfl
noncomputable def priceK {α : Type} (f : ℕ) (e : Bool) (c : ℕ) : List Seg → List Total → (Q × ℕ → α) → α
  | [],_,k => k (zeroQ,0)
  | _::_,[],k => k (zeroQ,0)
  | g::l,A::T,k => priceK f e c l T fun r => match g.obs.contains (f,e) with
    | true => (addQ ((endEntry A g f e).1.getD c zeroQ) r.1).fc fun q => k (q,r.2)
    | false => sN (Nat.add g.n r.2) fun y => k (r.1,y)
theorem priceK_eq {α : Type} (f : ℕ) (e : Bool) (c : ℕ) : ∀ (l : List Seg) (T : List Total) (k : Q × ℕ → α),
    priceK f e c l T k = k (priceAcc f e c l T)
  | [],_,_ => rfl
  | _::_,[],_ => rfl
  | g::l,A::T,k => by
    rw [priceK,priceK_eq f e c l T,priceAcc]
    cases g.obs.contains (f,e)
    · exact sN_eq _ _
    · simp only [Q.fc_eq,addQ_eq]
      rfl
noncomputable def gradK {α : Type} (f : ℕ) (e : Bool) : List Seg → List Total → (Q × ℕ → α) → α
  | [],_,k => k (zeroQ,0)
  | _::_,[],k => k (zeroQ,0)
  | g::l,A::T,k => gradK f e l T fun r => match g.obs.contains (f,e) with
    | true => (addQ (endEntry A g f e).2 r.1).fc fun q => k (q,r.2)
    | false => sN (Nat.add (Nat.mul 64 g.n) r.2) fun y => k (r.1,y)
theorem gradK_eq {α : Type} (f : ℕ) (e : Bool) : ∀ (l : List Seg) (T : List Total) (k : Q × ℕ → α),
    gradK f e l T k = k (gradAcc f e l T)
  | [],_,_ => rfl
  | _::_,[],_ => rfl
  | g::l,A::T,k => by
    rw [gradK,gradK_eq f e l T,gradAcc]
    cases g.obs.contains (f,e)
    · exact sN_eq _ _
    · simp only [Q.fc_eq,addQ_eq]
      rfl

/-! ### Comparison with literals -/
noncomputable def beqQ (X Y : Q) : Bool :=
  and (beqZ X.a Y.a) (and (beqZ X.b Y.b) (and (beqZ X.c Y.c) (and (Nat.beq X.w Y.w) (and (Nat.beq X.z Y.z) (Nat.beq X.r Y.r)))))
theorem beqQ_ok {X Y : Q} (h : beqQ X Y = true) : X = Y := by
  unfold beqQ at h
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  obtain ⟨a,b,c,w,z,r⟩ := X
  obtain ⟨a',b',c',w',z',r'⟩ := Y
  have e₁ := beqZ_ok h₁; have e₂ := beqZ_ok h₂; have e₃ := beqZ_ok h₃
  have e₄ := Nat.eq_of_beq_eq_true h₄; have e₅ := Nat.eq_of_beq_eq_true h₅; have e₆ := Nat.eq_of_beq_eq_true h₆
  simp only at e₁ e₂ e₃ e₄ e₅ e₆
  rw [e₁,e₂,e₃,e₄,e₅,e₆]
/-- `F c` holds for `c < n`. -/
noncomputable def allB (F : ℕ → Bool) (n : ℕ) : Bool := Nat.rec (motive := fun _ => Bool) true (fun c ih => and (F c) ih) n
theorem allB_ok {F : ℕ → Bool} : ∀ {n : ℕ}, allB F n = true → ∀ c < n, F c = true
  | 0,_,_,h => absurd h (Nat.not_lt_zero _)
  | n+1,h,c,hc => by
    have h' : (F n && allB F n) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hc with h₁ | h₁
    · exact allB_ok h'.2 c h₁
    · exact h₁ ▸ h'.1
/-- All columns of cell `i`. -/
noncomputable def siteT (MT U : ℕ) (segs : List Seg) (Ts : List Total) (B : ℕ → List Q × ℕ × ℕ) (i : ℕ) : Bool :=
  allB (fun c => siteK MT i c segs Ts fun r => and (allZ beqQ r.1 (B c).1) (and (Nat.beq r.2.1 (B c).2.1) (Nat.beq r.2.2 (B c).2.2))) U
theorem siteT_ok {MT U : ℕ} {segs : List Seg} {Ts : List Total} {B : ℕ → List Q × ℕ × ℕ} {i : ℕ}
    (h : siteT MT U segs Ts B i = true) : ∀ c < U, siteAcc MT i c segs Ts = B c := by
  intro c hc
  have h₁ := allB_ok h c hc
  simp only [siteK_eq] at h₁
  rw [Bool.and_eq_true,Bool.and_eq_true] at h₁
  exact Prod.ext (forall₂_eq (allZ_ok (fun _ _ => beqQ_ok) h₁.1))
    (Prod.ext (Nat.eq_of_beq_eq_true h₁.2.1) (Nat.eq_of_beq_eq_true h₁.2.2))
/-- All columns and the slope of the end `(f,e)`. -/
noncomputable def endT (U : ℕ) (segs : List Seg) (Ts : List Total) (f : ℕ) (e : Bool) (B : ℕ → Q × ℕ) (G : Q × ℕ) : Bool :=
  and (allB (fun c => priceK f e c segs Ts fun r => and (beqQ r.1 (B c).1) (Nat.beq r.2 (B c).2)) U)
    (gradK f e segs Ts fun r => and (beqQ r.1 G.1) (Nat.beq r.2 G.2))
theorem endT_ok {U : ℕ} {segs : List Seg} {Ts : List Total} {f : ℕ} {e : Bool} {B : ℕ → Q × ℕ} {G : Q × ℕ}
    (h : endT U segs Ts f e B G = true) : (∀ c < U, priceAcc f e c segs Ts = B c) ∧ gradAcc f e segs Ts = G := by
  unfold endT at h
  rw [Bool.and_eq_true] at h
  have hp : ∀ {X Y : Q × ℕ}, (beqQ X.1 Y.1 && Nat.beq X.2 Y.2) = true → X = Y := fun h => by
    rw [Bool.and_eq_true] at h
    exact Prod.ext (beqQ_ok h.1) (Nat.eq_of_beq_eq_true h.2)
  refine ⟨fun c hc => ?_,?_⟩
  · have h₁ := allB_ok h.1 c hc
    simp only [priceK_eq] at h₁
    exact hp h₁
  · have h₁ := h.2
    simp only [gradK_eq] at h₁
    exact hp h₁
/-- The entries of a window from its tests, one per cell and one per cut end. -/
theorem acc_of {P : Panel} {segs : List Seg} {Ts : List Total} {sacc : ℕ → ℕ → List Q × ℕ × ℕ}
    {pacc : ℕ → Bool → ℕ → Q × ℕ} {gacc : ℕ → Bool → Q × ℕ}
    (hs : ∀ i < P.cells.length, siteT P.MT P.U segs Ts (sacc i) i = true)
    (hp : ∀ i < P.U, ∀ e, endT P.U segs Ts (cutAt P i) e (pacc (cutAt P i) e) (gacc (cutAt P i) e) = true) :
    AccOK P segs Ts sacc pacc gacc where
  site i hi := siteT_ok (hs i hi)
  price i hi s := (endT_ok (hp i hi s)).1
  grad i hi s := (endT_ok (hp i hi s)).2

end W19.Cube
