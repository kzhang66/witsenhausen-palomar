/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V21Tot

@[expose] public section

/-! **The test of a segment by packed blocks** and its soundness. -/
namespace W21
open W19 W19.Cube Finset
set_option autoImplicit false

/-! ### Test of the stored constants -/
/-- `encN` by halving, for the kernel; `K = 0` gives plain sums. -/
noncomputable def encB (K : ℕ) (u : ℕ → ℕ) (d : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun a => u a) (fun d ih a => Nat.add (ih a) (sN (Nat.add a (Nat.pow 2 d)) fun b => Nat.shiftLeft (ih b) (Nat.mul K (Nat.pow 2 d)))) d
theorem encB_eq (K : ℕ) (u : ℕ → ℕ) : ∀ d a, encB K u d a = encN K (2^d) (fun l => u (a+l)) := by
  intro d
  induction d with
  | zero => intro a; simp [encB,encN]
  | succ d ih =>
    intro a
    have e : encB K u (d+1) a = encB K u d a+(encB K u d (a+2^d)) <<< (K*2^d) := by
      show Nat.add _ (sN _ _) = _
      rw [sN_eq]; rfl
    rw [e,ih,ih,pow_succ,mul_two,encN_split,Nat.shiftLeft_eq,mul_comm (encN K (2^d) _)]
    congr 2
    exact encN_congr fun l _ => by rw [add_assoc]
/-- Compare a constant with its lanes. -/
noncomputable def eqB (d X K L : ℕ) (u : ℕ → ℕ) : Bool := Nat.beq X (encB K (fun l => cd (Nat.blt l L) (u l) 0) d 0)
noncomputable def leB (d X L : ℕ) (u : ℕ → ℕ) : Bool := Nat.ble (encB 0 (fun l => cd (Nat.blt l L) (u l) 0) d 0) X
theorem encB_all {d L : ℕ} (hd : L ≤ 2^d) (K : ℕ) (u : ℕ → ℕ) : encB K (fun l => cd (Nat.blt l L) (u l) 0) d 0 = encN K L u := by
  rw [encB_eq]
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hd
  rw [hr,encN_split]
  have h₁ : encN K r (fun s => (fun l => cd (Nat.blt (0+l) L) (u (0+l)) 0) (L+s)) = 0 := by
    unfold encN
    refine sum_eq_zero fun s _ => ?_
    have : Nat.blt (0+(L+s)) L = false := by
      cases h : Nat.blt (0+(L+s)) L
      · rfl
      · have := Nat.blt_eq.mp h; omega
    beta_reduce
    rw [this]; exact zero_mul _
  rw [h₁,mul_zero,add_zero]
  exact encN_congr fun l hl => by
    have : Nat.blt (0+l) L = true := Nat.blt_eq.mpr (by omega)
    rw [this,zero_add]; rfl
theorem eqB_ok {d X K L : ℕ} (hd : L ≤ 2^d) {u v : ℕ → ℕ} (h : eqB d X K L u = true) (hu : ∀ l < L, u l = v l) : X = encN K L v := by
  have := Nat.eq_of_beq_eq_true h
  rw [encB_all hd] at this
  rw [this]; exact encN_congr hu
theorem leB_ok {d X L : ℕ} (hd : L ≤ 2^d) {u v : ℕ → ℕ} (h : leB d X L u = true) (hu : ∀ l < L, u l = v l) : ∑ l ∈ range L, v l ≤ X := by
  have := Nat.le_of_ble_eq_true h
  rw [encB_all hd] at this
  refine le_trans (le_of_eq ?_) this
  unfold encN
  exact sum_congr rfl fun l hl => by rw [hu l (mem_range.mp hl)]; simp

def lowB (h : Sh) (l : ℕ) : Bool := Nat.ble (Nat.mod l h.E) h.D
def paB (h : Sh) (l : ℕ) : Bool := and (Nat.blt l h.E) (lowB h l)
def pbB (h : Sh) (l : ℕ) : Bool := and (and (Nat.ble h.E l) (Nat.blt l (Nat.mul h.E (Nat.succ h.nb)))) (lowB h l)
def pcB (h : Sh) (l : ℕ) : Bool := and (Nat.ble (Nat.mul h.E (Nat.succ h.nb)) l) (lowB h l)
def pqB (h : Sh) (l : ℕ) : Bool := and (Nat.ble (Nat.mul h.E (Nat.succ h.nb)) l) (Nat.beq (Nat.mod l h.E) (Nat.pred h.E))
theorem cd_iff {α : Type} {b : Bool} {p : Prop} [Decidable p] (h : b = true ↔ p) (x y : α) : cd b x y = if p then x else y := by
  cases b
  · rw [if_neg fun hp => by simpa using h.mpr hp]; rfl
  · rw [if_pos (h.mp rfl)]; rfl
theorem lowB_iff (h : Sh) (l : ℕ) : lowB h l = true ↔ l%h.E ≤ h.D := by unfold lowB; rw [Nat.ble_eq]; rfl
theorem paB_iff (h : Sh) (l : ℕ) : paB h l = true ↔ h.pa l := by
  show (Nat.blt l h.E && lowB h l) = true ↔ _
  rw [Bool.and_eq_true,lowB_iff,Nat.blt_eq]
theorem pbB_iff (h : Sh) (l : ℕ) : pbB h l = true ↔ h.pb l := by
  show ((Nat.ble h.E l && Nat.blt l (h.E*(h.nb+1))) && lowB h l) = true ↔ _
  rw [Bool.and_eq_true,Bool.and_eq_true,lowB_iff,Nat.blt_eq,Nat.ble_eq,Nat.add_comm h.nb 1]
theorem pcB_iff (h : Sh) (l : ℕ) : pcB h l = true ↔ h.pc l := by
  show (Nat.ble (h.E*(h.nb+1)) l && lowB h l) = true ↔ _
  rw [Bool.and_eq_true,lowB_iff,Nat.ble_eq,Nat.add_comm h.nb 1]
theorem pqB_iff (h : Sh) (l : ℕ) : pqB h l = true ↔ (h.E*(1+h.nb) ≤ l ∧ l%h.E = h.E-1) := by
  show (Nat.ble (h.E*(h.nb+1)) l && Nat.beq (l%h.E) (h.E-1)) = true ↔ _
  rw [Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,Nat.add_comm h.nb 1]

/-- All stored constants of a shape. -/
noncomputable def shT (h : Sh) (L₀ d : ℕ) : List Bool :=
  [Nat.beq h.K (h.k+1),Nat.beq h.s 40,Nat.ble 100 h.k,Nat.ble 1 h.D,Nat.beq h.E (2*h.D+1),Nat.beq h.L (h.E*(1+h.nb+h.nc)),
   Nat.beq h.KE (h.K*h.E),Nat.beq h.sc (h.K*(h.E*(h.nb+1))),Nat.beq h.nb 0 || Nat.beq h.nc L₀,Nat.ble h.nb h.nc,
   h.marks.all fun m => Nat.blt m h.nb,decide h.marks.Nodup,h.prs.all fun m => Nat.blt m h.nc,decide h.prs.Nodup,
   Nat.ble (h.L+h.E) (2^d),
   Nat.beq h.half (2^h.k),Nat.beq h.top (2^h.K-1),
   eqB d h.O h.K h.L (fun _ => h.half),eqB d h.Oa h.K h.E (fun _ => h.half),eqB d h.Ob h.K (h.E*h.nb) (fun _ => h.half),
   Nat.beq h.Ma (2^(h.K*h.E)-1),Nat.beq h.Mb (2^(h.K*(h.E*h.nb))-1),Nat.beq h.Ml (2^(h.K*(h.E*(1+h.nb)))-1),
   eqB d h.OH h.K h.L (fun l => cd (Nat.blt l (h.E*(1+h.nb))) 0 h.half),eqB d h.O3 h.K (h.L+h.E) (fun _ => h.half),
   Nat.beq h.lim (2^(h.k-2)),Nat.beq h.lim2 (2^(h.k-1)),eqB d h.one h.K h.L (fun _ => 1),
   eqB d h.O2 h.K h.L (fun _ => h.half+2^(h.s-1)),eqB d h.msk h.K h.L (fun _ => 2^(h.K-h.s)-1),Nat.beq h.kk (h.k-h.s),
   eqB d h.low h.K h.L (fun _ => 2^h.kk-1),Nat.beq h.lw (2^h.kk-1),
   eqB d h.ka h.K h.L (fun l => cd (paB h l) h.top 0),eqB d h.kb h.K h.L (fun l => cd (pbB h l) h.top 0),eqB d h.kc h.K h.L (fun l => cd (pcB h l) h.top 0),
   eqB d h.dr h.K h.L (fun l => cd (lowB h l) 0 h.top),eqB d h.keep h.K h.L (fun l => cd (lowB h l) h.top 0),
   eqB d h.fix h.K h.L (fun l => cd (lowB h l) (h.half-2^h.kk) h.half),
   leB d h.na h.L (fun l => cd (paB h l) 1 0),leB d h.nw h.L (fun l => cd (pbB h l) 1 0),leB d h.nz h.L (fun l => cd (pcB h l) 1 0),
   leB d h.pad h.L (fun l => cd (lowB h l) 1 2),
   Nat.beq h.u (2^h.s),Nat.ble (1+h.nb+h.nc) h.cnt,Nat.beq h.full (2^(h.K*h.L)-1),eqB d h.lowk h.K h.L (fun _ => Nat.pred h.half),
   eqB d h.kq h.K h.L (fun l => cd (pqB h l) h.top 0)]
noncomputable def allB (l : List Bool) : Bool := List.rec (motive := fun _ => Bool) true (fun a _ ih => and a ih) l
theorem allB_cons {a : Bool} {l : List Bool} (h : allB (a::l) = true) : a = true ∧ allB l = true := by
  have h' : (a && allB l) = true := h
  rwa [Bool.and_eq_true] at h'
theorem shT_ok {h : Sh} {L₀ d : ℕ} (ok : allB (shT h L₀ d) = true) : h.Fits L₀ := by
  unfold shT at ok
  obtain ⟨a01,ok⟩ := allB_cons ok; obtain ⟨a02,ok⟩ := allB_cons ok; obtain ⟨a03,ok⟩ := allB_cons ok; obtain ⟨a04,ok⟩ := allB_cons ok
  obtain ⟨a05,ok⟩ := allB_cons ok; obtain ⟨a06,ok⟩ := allB_cons ok; obtain ⟨a07,ok⟩ := allB_cons ok; obtain ⟨a08,ok⟩ := allB_cons ok
  obtain ⟨a09,ok⟩ := allB_cons ok; obtain ⟨a10,ok⟩ := allB_cons ok; obtain ⟨a11,ok⟩ := allB_cons ok; obtain ⟨a12,ok⟩ := allB_cons ok
  obtain ⟨a13,ok⟩ := allB_cons ok; obtain ⟨a14,ok⟩ := allB_cons ok; obtain ⟨a15,ok⟩ := allB_cons ok; obtain ⟨a16,ok⟩ := allB_cons ok
  obtain ⟨a17,ok⟩ := allB_cons ok; obtain ⟨a18,ok⟩ := allB_cons ok; obtain ⟨a19,ok⟩ := allB_cons ok; obtain ⟨a20,ok⟩ := allB_cons ok
  obtain ⟨a21,ok⟩ := allB_cons ok; obtain ⟨a22,ok⟩ := allB_cons ok; obtain ⟨a23,ok⟩ := allB_cons ok; obtain ⟨a24,ok⟩ := allB_cons ok
  obtain ⟨a25,ok⟩ := allB_cons ok; obtain ⟨a26,ok⟩ := allB_cons ok; obtain ⟨a27,ok⟩ := allB_cons ok; obtain ⟨a28,ok⟩ := allB_cons ok
  obtain ⟨a29,ok⟩ := allB_cons ok; obtain ⟨a30,ok⟩ := allB_cons ok; obtain ⟨a31,ok⟩ := allB_cons ok; obtain ⟨a32,ok⟩ := allB_cons ok
  obtain ⟨a33,ok⟩ := allB_cons ok; obtain ⟨a34,ok⟩ := allB_cons ok; obtain ⟨a35,ok⟩ := allB_cons ok; obtain ⟨a36,ok⟩ := allB_cons ok
  obtain ⟨a37,ok⟩ := allB_cons ok; obtain ⟨a38,ok⟩ := allB_cons ok; obtain ⟨a39,ok⟩ := allB_cons ok; obtain ⟨a40,ok⟩ := allB_cons ok
  obtain ⟨a41,ok⟩ := allB_cons ok; obtain ⟨a42,ok⟩ := allB_cons ok; obtain ⟨a43,ok⟩ := allB_cons ok; obtain ⟨a44,ok⟩ := allB_cons ok
  obtain ⟨a45,ok⟩ := allB_cons ok; obtain ⟨a46,ok⟩ := allB_cons ok; obtain ⟨a47,ok⟩ := allB_cons ok; obtain ⟨a48,ok⟩ := allB_cons ok
  have q : ∀ {a b : ℕ}, Nat.beq a b = true → a = b := fun h => Nat.eq_of_beq_eq_true h
  have hL := Nat.le_of_ble_eq_true a15
  have hL₁ : h.L ≤ 2^d := by omega
  have hL₂ : h.E ≤ 2^d := by omega
  have hhalf := q a16
  have htop := q a17
  have hs := q a02
  have hK := q a01
  have hEL : h.E*h.nb ≤ 2^d := by
    refine le_trans ?_ hL₁
    rw [q a06]; exact Nat.mul_le_mul_left _ (by omega)
  refine Sh.Fits.mk (hK)
    (hs)
    (Nat.le_of_ble_eq_true a03)
    (Nat.le_of_ble_eq_true a04)
    (q a05)
    (q a06)
    (q a07)
    (q a08)
    ?_
    (Nat.le_of_ble_eq_true a10)
    (fun m hm => Nat.blt_eq.mp (List.all_eq_true.mp a11 m hm))
    (of_decide_eq_true a12)
    (fun m hm => Nat.blt_eq.mp (List.all_eq_true.mp a13 m hm))
    (of_decide_eq_true a14)
    (eqB_ok hL₁ a18 fun _ _ => hhalf)
    (eqB_ok hL₂ a19 fun _ _ => hhalf)
    (eqB_ok hEL a20 fun _ _ => hhalf)
    (q a21)
    (q a22)
    (q a23)
    (eqB_ok hL₁ a24 fun l _ => ?_)
    (eqB_ok hL a25 fun _ _ => hhalf)
    (htop)
    (hhalf)
    (q a26)
    (q a27)
    (eqB_ok hL₁ a28 fun _ _ => rfl)
    (eqB_ok hL₁ a29 fun _ _ => by rw [hhalf])
    (eqB_ok hL₁ a30 fun _ _ => rfl)
    (q a31)
    (eqB_ok hL₁ a32 fun _ _ => rfl)
    (q a33)
    (eqB_ok hL₁ a34 fun l _ => by rw [cd_iff (paB_iff h l),htop])
    (eqB_ok hL₁ a35 fun l _ => by rw [cd_iff (pbB_iff h l),htop])
    (eqB_ok hL₁ a36 fun l _ => by rw [cd_iff (pcB_iff h l),htop])
    (eqB_ok hL₁ a37 fun l _ => ?_)
    (eqB_ok hL₁ a38 fun l _ => by rw [cd_iff (lowB_iff h l),htop])
    (eqB_ok hL₁ a39 fun l _ => by rw [cd_iff (lowB_iff h l),hhalf])
    (leB_ok hL₁ a40 fun l _ => cd_iff (paB_iff h l) _ _)
    (leB_ok hL₁ a41 fun l _ => cd_iff (pbB_iff h l) _ _)
    (leB_ok hL₁ a42 fun l _ => cd_iff (pcB_iff h l) _ _)
    (leB_ok hL₁ a43 fun l _ => cd_iff (lowB_iff h l) _ _)
    (q a44)
    (Nat.le_of_ble_eq_true a45)
    (q a46)
    (eqB_ok hL₁ a47 fun _ _ => by rw [hhalf]; rfl)
    (eqB_ok hL₁ a48 fun l _ => by rw [cd_iff (pqB_iff h l),htop])
  · rw [Bool.or_eq_true] at a09
    exact a09.imp q q
  · rw [cd_iff (by rw [Nat.blt_eq] : Nat.blt l (h.E*(1+h.nb)) = true ↔ l < h.E*(1+h.nb)),hhalf]
  · rw [cd_iff (lowB_iff h l),htop]
    split_ifs <;> first | rfl | contradiction

/-- A nonzero stored digit at the slot `m`. -/
noncomputable def nzT (f : Fm) (S : Shape) (m : ℕ) (q : Q) : Bool :=
  and (Nat.blt q.w S.lim) (not (Nat.beq (Nat.land (Nat.shiftRight (raiseL S.F q.b) (Nat.mul f.K0 m)) f.top0) f.half0))
/-- Shapes, formats and slots fit the panel. -/
noncomputable def panB (h S : Sh) (f : Fm) (P : Panel) (d : ℕ) : Bool :=
  allB [allB (shT h P.S.L d),allB (shT S P.S.L 5),Nat.ble 1 h.nb,Nat.beq S.K h.K,Nat.beq S.k h.k,Nat.beq S.D h.D,Nat.beq S.nb 0,Nat.beq S.nc 0,
    Nat.beq f.K0 (P.S.F.k+1),Nat.beq f.top0 (2^(P.S.F.k+1)-1),Nat.beq f.half0 (2^P.S.F.k),Nat.beq f.q (56-h.s),Nat.beq f.hq (2^(P.S.F.k-f.q)),
    h.marks.all fun m => and (Nat.blt m P.S.L) (or (nzT f P.S m P.base) (or (P.steps.any fun s => nzT f P.S m s.2) (P.cells.any fun C => or (nzT f P.S m C.U) (nzT f P.S m C.tau))))]

theorem nz_on {S : Shape} {M : Marks S.L} (hS : S.Fits) {f : Fm} (hK : f.K0 = S.F.k+1) (ht : f.top0 = 2^(S.F.k+1)-1) (hh : f.half0 = 2^S.F.k)
    {m : ℕ} (hm : m < S.L) {x : ℝ} {q : Q} (hq : Mem S M 56 x q) (ok : nzT f S m q = true) : M.on m := by
  have ok' : (Nat.blt q.w S.lim && !(Nat.beq (Nat.land (Nat.shiftRight (raiseL S.F q.b) (Nat.mul f.K0 m)) f.top0) f.half0)) = true := ok
  rw [Bool.and_eq_true] at ok'
  obtain ⟨o₁,o₂⟩ := ok'
  have hl := Nat.blt_eq.mp o₁
  obtain ⟨u,v,k₀,k₁,k₂,k₃,k₄,k₅⟩ := hq.ex
  have hd : ∀ s < S.L, |u s| < 2^S.F.k := fun s hs => by
    have h₁ : (q.w:ℤ) < 2^S.F.k := by rw [hS.lim] at hl; exact_mod_cast hl
    exact ((norm1_digit hs).trans k₃).trans_lt h₁
  have e : Nat.land (Nat.shiftRight (raiseL S.F q.b) (Nat.mul f.K0 m)) f.top0 = (u m+2^S.F.k).toNat := by
    rw [raiseL_eq,hS.fmt.raised k₁ hd,hK,ht]
    exact encN_digit (u:=fun s => (u s+2^S.F.k).toNat) (fun s hs => raised_lt (hd s hs)) hm
  rw [e,hh] at o₂
  refine k₀ m fun hu => ?_
  rw [hu,zero_add] at o₂
  have : ((2:ℤ)^S.F.k).toNat = 2^S.F.k := by
    have : (2:ℤ)^S.F.k = ((2^S.F.k:ℕ):ℤ) := by push_cast; rfl
    rw [this,Int.toNat_natCast]
  rw [this] at o₂
  simp at o₂

theorem hasS_mem {S : Shape} {M : Marks S.L} : ∀ {l : List (ℤ × Q)} {δ : ℕ → ℝ}, HasS S M δ l → ∀ s ∈ l, ∃ x, Mem S M 56 x s.2
  | [],_,_,s,hs => by cases hs
  | a::l,δ,h,s,hs => by
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨_,h.1⟩
    · exact hasS_mem h.2 s hs
structure PanFit (h S : Sh) (f : Fm) (P : Panel) : Prop where
  hf : h.Fits P.S.L
  hS : S.Fits P.S.L
  nb : h.nb ≠ 0
  hs : Scal h S
  hF : FmFits h f P.S
  on : ∀ (M : Marks P.S.L) (D : Data) (e₀ : ℝ) (δ : ℕ → ℝ), PanelOK P M D → Mem P.S M 56 e₀ P.base → HasS P.S M δ P.steps → ∀ m ∈ h.marks, M.on m
theorem panB_ok {h S : Sh} {f : Fm} {P : Panel} {d : ℕ} (ok : panB h S f P d = true) : PanFit h S f P := by
  unfold panB at ok
  obtain ⟨a01,ok⟩ := allB_cons ok; obtain ⟨a02,ok⟩ := allB_cons ok; obtain ⟨a03,ok⟩ := allB_cons ok; obtain ⟨a04,ok⟩ := allB_cons ok
  obtain ⟨a05,ok⟩ := allB_cons ok; obtain ⟨a06,ok⟩ := allB_cons ok; obtain ⟨a07,ok⟩ := allB_cons ok; obtain ⟨a08,ok⟩ := allB_cons ok
  obtain ⟨a09,ok⟩ := allB_cons ok; obtain ⟨a10,ok⟩ := allB_cons ok; obtain ⟨a11,ok⟩ := allB_cons ok; obtain ⟨a12,ok⟩ := allB_cons ok
  obtain ⟨a13,ok⟩ := allB_cons ok; obtain ⟨a14,ok⟩ := allB_cons ok
  have q : ∀ {a b : ℕ}, Nat.beq a b = true → a = b := fun h => Nat.eq_of_beq_eq_true h
  refine ⟨shT_ok a01,shT_ok a02,?_,⟨q a04,q a05,q a06,q a07,q a08⟩,⟨q a09,q a10,q a11,q a12,q a13⟩,?_⟩
  · have := Nat.le_of_ble_eq_true a03; omega
  · intro M D e₀ δ hP h₀ hδ m hm
    have h₁ := List.all_eq_true.mp a14 m hm
    have h₂ : (Nat.blt m P.S.L && (nzT f P.S m P.base || ((P.steps.any fun s => nzT f P.S m s.2) || P.cells.any fun C => or (nzT f P.S m C.U) (nzT f P.S m C.tau)))) = true := h₁
    rw [Bool.and_eq_true,Bool.or_eq_true,Bool.or_eq_true,List.any_eq_true,List.any_eq_true] at h₂
    obtain ⟨h₃,h₂⟩ := h₂
    have hm' := Nat.blt_eq.mp h₃
    rcases h₂ with h₂ | ⟨s,hs,h₂⟩ | ⟨C,hC,h₄⟩
    · exact nz_on hP.fits (q a09) (q a10) (q a11) hm' h₀ h₂
    · obtain ⟨x,hx⟩ := hasS_mem hδ s hs
      exact nz_on hP.fits (q a09) (q a10) (q a11) hm' hx h₂
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hC
    have hc := hP.cell i (by rw [←hP.len]; exact hi)
    have e : cellAt P i = P.cells[i] := by unfold cellAt; rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]; rfl
    rw [e] at hc
    have h₅ : (nzT f P.S m P.cells[i].U || nzT f P.S m P.cells[i].tau) = true := h₄
    rw [Bool.or_eq_true] at h₅
    rcases h₅ with h₅ | h₅
    · exact nz_on hP.fits (q a09) (q a10) (q a11) hm' hc.U h₅
    · exact nz_on hP.fits (q a09) (q a10) (q a11) hm' hc.tau h₅

/-! ### Comparison with the stored total -/
theorem fitL_ok {h : Sh} {f : Fm} {C : LayP} : ∀ {l : List W} {k n : ℕ}, fitL h f C l k n = true →
    Fam k (packs C k n) (fun m q => ∃ n', q = packAt C n' ∧ fitT h f C n' (l.getD m (raw 0)) = true) := by
  intro l
  induction l with
  | nil =>
    intro k n hk
    obtain rfl : k = 0 := Nat.eq_of_beq_eq_true hk
    exact Fam.nil
  | cons A l ih =>
    intro k n hk
    cases k with
    | zero => exact Bool.noConfusion hk
    | succ k =>
      have hk' : (fitT h f C n A && sN (restAt C n) fun n => fitL h f C l k n) = true := hk
      rw [Bool.and_eq_true,sN_eq] at hk'
      exact Fam.cons ⟨n,rfl,hk'.1⟩ (ih hk'.2)
theorem forall₂_get {α β : Type} {R : α → β → Prop} {l : List α} {m : List β} (h : List.Forall₂ R l m) (d : α) : ∀ i (hi : i < m.length), R (l.getD i d) m[i] := by
  induction h with
  | nil => intro i hi; exact absurd hi (Nat.not_lt_zero i)
  | cons h₁ _ ih =>
    intro i hi
    cases i with
    | zero => exact h₁
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ hi)

/-- The stored total has the right shape. -/
def lenT (P : Panel) (g : Seg) (t : Lit) : Bool :=
  Nat.beq t.site.length g.site.length && (t.site.all (fun l => Nat.beq l.length P.U) && (Nat.beq t.rem.length g.site.length &&
    (t.rem.all (fun l => Nat.beq l.length P.U) && Nat.beq t.ends.length g.obs.length)))
/-- **The test of one segment.** -/
noncomputable def segB (h S : Sh) (f : Fm) (C : LayP) (P : Panel) (g : Seg) (l : List Blk) (t : Lit) : Bool :=
  lenT P g t && (cover l g.j0 g.n && (l.all (blkOK h P g.site g.obs) && fitS h f C P (sumB h S P (panT h f P) g.site g.obs l) t))

/-- What the later modules need of a segment: the total and the bounds of what is left out. -/
def SegGood (P : Panel) (g : Seg) (A : Total) : Prop :=
  ∀ (M : Marks P.S.L) (D : Data) (e₀ : ℝ) (δ : ℕ → ℝ), PanelOK P M D → 0 < P.H → Mem P.S M 56 e₀ P.base → HasS P.S M δ P.steps →
    TotalOK P M D (shiftY P e₀ δ) (shiftJ P δ) g 56 56 g.n A ∧ ∀ k < g.n, FarRow P D g.site g.obs (shiftY P e₀ δ (g.j0+(k:ℤ))) (shiftJ P δ (g.j0+(k:ℤ)))

theorem segB_sound {h S : Sh} {f : Fm} {C : LayP} {P : Panel} {g : Seg} {l : List Blk} {t : Lit} (hp : PanFit h S f P) (ok : segB h S f C P g l t = true) :
    SegGood P g (t.tot C P) := by
  unfold segB at ok
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨o₁,o₂,o₃,o₄⟩ := ok
  unfold lenT at o₁
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at o₁
  obtain ⟨l₁,l₂,l₃,l₄,l₅⟩ := o₁
  have l₁ := Nat.eq_of_beq_eq_true l₁
  have l₃ := Nat.eq_of_beq_eq_true l₃
  have l₅ := Nat.eq_of_beq_eq_true l₅
  intro M D e₀ δ hP hH h₀ hδ
  have hf := hp.hf
  set A := sumB h S P (panT h f P) g.site g.obs l with hA
  have o₄' : (A.ok && (allZ (fun t s => allZ (fun q n => fitL h f C q (Nat.succ P.MT) n) t s) A.site t.site &&
    (allZ (fun t s => allZ Nat.ble t s) A.rem t.rem && allZ (fun (e : List W × W) n => (fitL h f C e.1 P.U n && fitT h f C (skip C P.U n) e.2)) A.ends t.ends))) = true := o₄
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at o₄'
  obtain ⟨p₁,p₂,p₃,p₄⟩ := o₄'
  have H := sumB_ok (site:=g.site) (obs:=g.obs) hf hp.nb hp.hS hp.hs hp.hF hP hH h₀ hδ l g.j0 g.n o₂ o₃ p₁
  have hon := hp.on M D e₀ δ hP h₀ hδ
  have fit := fun {y : ℝ} {B : W} {n : ℕ} (hB : SumW h M y B) (hn : fitT h f C n B = true) => fitT_ok hf hp.nb hp.hF hon hB hn
  have r₁ : List.Forall₂ (fun (t : List (List W)) s => List.Forall₂ (fun q n => fitL h f C q (P.MT+1) n = true) t s) A.site t.site := allZ_ok (fun _ _ h => allZ_ok (fun _ _ h => h) h) p₂
  have r₂ : List.Forall₂ (fun (t s : List ℕ) => List.Forall₂ (· ≤ ·) t s) A.rem t.rem := allZ_ok (fun _ _ h => allZ_ok (fun _ _ h => Nat.le_of_ble_eq_true h) h) p₃
  have r₃ : List.Forall₂ (fun (e : List W × W) n => fitL h f C e.1 P.U n = true ∧ fitT h f C (skip C P.U n) e.2 = true) A.ends t.ends := allZ_ok (fun _ _ h => by rwa [Bool.and_eq_true] at h) p₄
  have lsite : ∀ a (ha : a < t.site.length), t.site[a].length = P.U := fun a ha => Nat.eq_of_beq_eq_true (List.all_eq_true.mp l₂ _ (List.getElem_mem ha))
  have lrem : ∀ a (ha : a < t.rem.length), t.rem[a].length = P.U := fun a ha => Nat.eq_of_beq_eq_true (List.all_eq_true.mp l₄ _ (List.getElem_mem ha))
  refine ⟨⟨?_,?_,?_⟩,H.far⟩
  · refine ⟨(List.length_map _).trans l₁,fun a ha i hi => ?_⟩
    have ha' : a < t.site.length := by simpa [Lit.tot] using ha
    have e₁ : (t.tot C P).site[a] = t.site[a].map fun n => packs C (P.MT+1) n := List.getElem_map _
    rw [e₁]
    refine ⟨(List.length_map _).trans (lsite a ha'),fun c hc => ?_⟩
    have hc' : c < t.site[a].length := by simpa using hc
    rw [List.getElem_map]
    have h₁ := forall₂_get (forall₂_get r₁ [] a ha') [] c hc'
    refine (fitL_ok h₁).mono fun m q hm hq => ?_
    obtain ⟨n',rfl,hn'⟩ := hq
    exact fit (H.site a i hi c (by rw [←lsite a ha']; exact hc') m hm) hn'
  · refine ⟨l₃,fun a ha i hi => ⟨lrem a ha,fun c hc b β hb₀ hb hβ => ?_⟩⟩
    have hcU : c < P.U := by rw [←lrem a ha]; exact hc
    have h₁ := forall₂_get (forall₂_get r₂ [] a ha) 0 c hc
    have ha' : a < t.site.length := by rw [l₁,←l₃]; exact ha
    have hc' : c < t.site[a].length := by rw [lsite a ha']; exact hcU
    have hne : ((A.site.getD a []).getD c []).getD 0 (raw 0) ≠ W.bad := by
      obtain ⟨q,_,n',_,hn'⟩ := fam_get (fitL_ok (forall₂_get (forall₂_get r₁ [] a ha') [] c hc')) (Nat.succ_pos P.MT)
      intro hh
      rw [hh] at hn'
      exact absurd hn' (by simp [fitT,Wc])
    exact (H.rem a i hi c hcU hne b β hb₀ hb hβ).trans (by exact_mod_cast h₁)
  · refine ⟨(List.length_map _).trans l₅,fun a ha x hx => ?_⟩
    have ha' : a < t.ends.length := by simpa [Lit.tot] using ha
    have e₁ : (t.tot C P).ends[a] = (packs C P.U t.ends[a],packAt C (skip C P.U t.ends[a])) := List.getElem_map _
    rw [e₁]
    have h₁ := forall₂_get r₃ ([],raw 0) a ha'
    refine ⟨(fitL_ok h₁.1).mono fun c q hc hq => ?_,fit (H.grad a x hx) h₁.2⟩
    obtain ⟨n',rfl,hn'⟩ := hq
    exact fit (H.price a x hx c hc) hn'
end W21
