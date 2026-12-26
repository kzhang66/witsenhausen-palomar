/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.W10Fast
public import WitsBenchmark.V21Use

@[expose] public section

/-! **The site test with one rounding for each column.** At a site with signal `β` the packs `V m` of `exp(-β^2/2) (4β)^m` are
computed once; the entry of a column is the sum of the unrounded products with the accumulated coefficients. -/
namespace W10
open W19 W19.Cube Finset
set_option autoImplicit false
set_option maxRecDepth 4000
set_option Elab.async false
set_option maxHeartbeats 100000

/-! ### Sum of products -/
/-- `A + ∑ P_m V_m`, unrounded. -/
def dotR : List Q → List Q → Q → Q
  | P::l,V::m,A => dotR l m (A.add (P.raw V))
  | _,_,A => A
theorem dotR_ok {S : Shape} {M : Marks S.L} {e e' : ℕ} : ∀ {l m : List Q} {x v : ℕ → ℝ} {a : ℝ} {A : Q}, HasL S M e x l →
    HasL S M e' v m → l.length = m.length → Mem S M (e+e') a A →
    Mem S M (e+e') (a+∑ i ∈ range l.length, x i*v i) (dotR l m A)
  | [],[],_,_,_,_,_,_,_,h => by simpa [dotR] using h
  | P::l,V::m,x,v,a,A,hx,hv,hl,h => by
    have h₁ := dotR_ok (a:=a+x 0*v 0) hx.2 hv.2 (by simpa using hl) (h.add (hx.1.mulRaw hv.1))
    rw [List.length_cons,sum_range_succ']
    have e₁ : a+(∑ i ∈ range l.length, x (i+1)*v (i+1)+x 0*v 0) = a+x 0*v 0+∑ i ∈ range l.length, x (i+1)*v (i+1) := by ring
    rw [e₁]
    exact h₁
  | [],_::_,_,_,_,_,_,_,hl,_ => by simp at hl
  | _::_,[],_,_,_,_,_,_,hl,_ => by simp at hl

/-- Value at scale `2^112` of a column; `r` the accumulated entry, `V` the packs of `E y^m`. -/
def colQ (S : Shape) (r : List Q × ℕ × ℕ) (V : List Q) (E : ℕ) : Q :=
  (S.tidy (dotR r.1 V zeroQ)).pad (r.2.1*E+r.2.2*2^56)
theorem colQ_ok {S : Shape} {M : Marks S.L} (hS : S.Fits) (hs : S.s = 56) {β : ℝ} {B : Q} (hB : Mem S M 56 β B)
    {r : List Q × ℕ × ℕ} {x : ℕ → ℝ} {err far : ℝ} (hx : HasL S M 56 x r.1) (h₁ : |err| *2^56 ≤ r.2.1) (h₂ : |far| *2^56 ≤ r.2.2) :
    Mem S M 112 (Real.exp (-(β^2/2))*(∑ m ∈ range r.1.length, x m*(4*β)^m+err)+far)
      (colQ S r (S.pows (B.times 4) r.1.length (S.gexp (S.sq B))) (S.gexp (S.sq B)).mag) := by
  have hp : (0:ℝ) < 2^56 := by positivity
  have h4 : Mem S M 56 (4*β) (B.times 4) := by
    have := hB.times 4
    push_cast at this
    exact this
  have hE := (hB.sq hS hs).gexp hS hs
  obtain ⟨hV,hl⟩ := pows_ok hS hs h4 r.1.length hE
  have h := (dotR_ok hx hV hl.symm (zeroQ_ok S M (56+56))).tidy hS
  refine h.weaken ?_
  have hm := hE.mag
  rw [abs_mul,abs_of_pos hp] at hm
  have e : (Real.exp (-(β^2/2))*(∑ m ∈ range r.1.length, x m*(4*β)^m+err)+far)*2^(56+56)-
      (0+∑ i ∈ range r.1.length, x i*(Real.exp (-(β^2/2))*(4*β)^i))*2^(56+56) =
      (err*2^56)*(Real.exp (-(β^2/2))*2^56)+(far*2^56)*2^56 := by
    have : ∑ i ∈ range r.1.length, x i*(Real.exp (-(β^2/2))*(4*β)^i) =
        Real.exp (-(β^2/2))*∑ m ∈ range r.1.length, x m*(4*β)^m := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
    rw [this,pow_add]
    ring
  rw [e]
  have ha : |err*2^56| ≤ (r.2.1:ℝ) := by rwa [abs_mul,abs_of_pos hp]
  have hb : |far*2^56| ≤ (r.2.2:ℝ) := by rwa [abs_mul,abs_of_pos hp]
  have hc : |Real.exp (-(β^2/2))*2^56| ≤ ((S.gexp (S.sq B)).mag:ℝ) := by rwa [abs_mul,abs_of_pos hp]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul (far*2^56),abs_of_pos hp]
  push_cast
  exact add_le_add (mul_le_mul ha hc (abs_nonneg _) (Nat.cast_nonneg _)) ((mul_le_mul_of_nonneg_right hb hp.le).trans_eq (by norm_num))

/-- From scale `2^112` to `2^56`. -/
theorem lower {V : ℝ} {a : ℤ} {d : ℕ} (h : |V*2^112-(a:ℝ)| ≤ (d:ℝ)) : |V*2^56-((Int.shiftRight a 56:ℤ):ℝ)| ≤ ((d >>> 56+2:ℕ):ℝ) := by
  have hp : (0:ℝ) < 2^56 := by positivity
  have h₁ : Int.shiftRight a 56 = a/2^56 := by
    have := Int.shiftRight_eq_div_pow a 56
    push_cast at this
    exact this
  rw [h₁]
  have h₂ : (((a/2^56:ℤ):ℝ))*2^56 ≤ a := by exact_mod_cast Int.ediv_mul_le a (by norm_num : (2^56:ℤ) ≠ 0)
  have h₃ : (a:ℝ) < (((a/2^56:ℤ):ℝ)+1)*2^56 := by exact_mod_cast Int.lt_ediv_add_one_mul_self a (by norm_num : (0:ℤ) < 2^56)
  have h₄ : (d:ℝ) < ((d >>> 56:ℕ):ℝ)*2^56+2^56 := by
    rw [Nat.shiftRight_eq_div_pow]
    have := Nat.lt_div_mul_add (a:=d) (b:=2^56) (by positivity)
    exact_mod_cast this
  have h₅ : V*2^112 = V*2^56*2^56 := by ring
  rw [h₅,abs_le] at h
  generalize a/2^56 = q at h₂ h₃ ⊢
  push_cast
  rw [abs_le]
  constructor
  · linarith [h.1]
  · linarith [h.2]

/-- Column test at a site. -/
def colT (S : Shape) (H : ℕ) (r : List Q × ℕ × ℕ) (V : List Q) (E : ℕ) (L : ℤ) (lam : ℕ) (mid rad : ℤ) : Bool :=
  bulkOK Dk H lam L (Int.shiftRight (colQ S r V E).a 56) ((colQ S r V E).dev >>> 56+2) mid rad
/-- All columns of a site with signal pack `B`; every column has `N` coefficients. -/
def siteN (P : Panel) (N n : ℕ) (LI : ℕ → ℤ) (lam : ℕ → ℕ) (acc : ℕ → List Q × ℕ × ℕ) (B : Q) (z : Rec.Site) : Bool :=
  (List.range n).all fun c => Nat.beq (acc c).1.length N &&
    colT P.S P.H (acc c) (P.S.pows (B.times 4) N (P.S.gexp (P.S.sq B))) (P.S.gexp (P.S.sq B)).mag (LI c) (lam c) (Rec.atD z.u c) (Rec.atD z.ρ c)

variable {P : Panel} {M : Marks P.S.L} {D : Data} {Y J : ℤ → ℝ}
/-- **The sample inequality from the new test** (statement of `W21.site_real`). -/
theorem site_real (hP : PanelOK P M D) {segs : List Seg} {Ts : List Total} (hS : W21.SegsFar P M D Y J segs Ts)
    (hch : chainOK (-(57*P.H)) segs (57*P.H+1) = true) (hH : 0 < P.H) {N n i c : ℕ} (hi : i < D.C)
    (hc : c < P.U) (hn : c < n) {β : ℝ} {B : Q} (hB : Mem P.S M 56 β B)
    (hβ : |β| * 2^56 ≤ (cellAt P i).bz) {LI : ℕ → ℤ} {lam : ℕ → ℕ} (hl : 0 < lam c)
    {acc : ℕ → List Q × ℕ × ℕ} (ha : siteAcc P.MT i c segs Ts = acc c) {z : Rec.Site}
    (h : siteN P N n LI lam acc B z = true) :
    |(0.04*((LI c:ℝ)/Dk)-Real.exp (-(β^2/2))*(∑ j ∈ Finset.Icc (-(57*P.H):ℤ) (57*P.H),
        siteV D (Y j) i β*D.speed (Y j) (J j) (cutAt P c) c i)/P.H)/((lam c:ℝ)/Dk)-
          (Rec.atD z.u c:ℝ)/2^36|+6e-7 ≤ (Rec.atD z.ρ c:ℝ)/2^36 := by
  unfold siteN at h
  rw [List.all_eq_true] at h
  have hb := h c (List.mem_range.mpr hn)
  rw [Bool.and_eq_true,Nat.beq_eq] at hb
  obtain ⟨hN,hb⟩ := hb
  subst hN
  obtain ⟨x,err,far,h₁,h₂,h₃,h₄,h₅⟩ := W21.siteAcc_ok hP hi hc hβ segs Ts hS
  rw [ha] at h₁ h₂ h₃ h₄
  have hV := (colQ_ok hP.fits hP.s56 hB h₁ h₃ h₄).dev
  rw [h₂,←h₅,←mesh_segs P.H _ segs hch,←h₂] at hV
  have e : Real.exp (-(β^2/2))*(∑ j ∈ Finset.Icc (-(57*P.H):ℤ) (57*P.H),
      siteV D (Y j) i β*D.speed (Y j) (J j) (cutAt P c) c i) =
      ∑ j ∈ Finset.Icc (-(57*P.H):ℤ) (57*P.H), siteTerm P D Y J i c β j := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold siteTerm sP
    ring
  rw [e]
  exact bulk_entry Dk_pos' (lower hV) hH hl hb

/-! ### Forms for the kernel -/
/-- `A.add (P.raw V)` with every entry forced; `G` is the size of `V`. -/
noncomputable def stepK {α : Type} (P V A : Q) (g : Q → α) : α := (FR.qadd A (FR.raw P V)).fc g
theorem stepK_eq {α : Type} (P V A : Q) (g : Q → α) : stepK P V A g = g (A.add (P.raw V)) := by
  rw [stepK,Q.fc_eq,FR.qadd_eq,FR.raw_eq]
noncomputable def dotK {α : Type} (l : List Q) : List Q → Q → (Q → α) → α :=
  List.rec (motive := fun _ => List Q → Q → (Q → α) → α) (fun _ A g => g A)
    (fun P _ ih m A g => List.rec (motive := fun _ => α) (g A) (fun V m _ => stepK P V A fun A => ih m A g) m) l
theorem dotK_eq {α : Type} (l m : List Q) (A : Q) (g : Q → α) : dotK l m A g = g (dotR l m A) := by
  induction l generalizing m A with
  | nil => rfl
  | cons P l ih =>
    cases m with
    | nil => rfl
    | cons V m =>
      show stepK P V A (fun A => dotK l m A g) = _
      rw [stepK_eq,ih]
      rfl
/-- `Shape.pows`. -/
noncomputable def powsK {α : Type} (K : Pre) (y : Q) (n : ℕ) : Q → (List Q → α) → α :=
  Nat.rec (motive := fun _ => Q → (List Q → α) → α) (fun _ g => g []) (fun _ ih z g => mulK K z y fun t => ih t fun l => g (z::l)) n
theorem powsK_eq {α : Type} {S : Shape} (hS : S.Fits) (y : Q) (n : ℕ) (z : Q) (g : List Q → α) :
    powsK (pre S) y n z g = g (S.pows y n z) := by
  induction n generalizing z g with
  | zero => rfl
  | succ n ih =>
    show mulK (pre S) z y (fun t => powsK (pre S) y n t fun l => g (z::l)) = _
    rw [mulK_eq hS,ih,Shape.pows,Q.force_eq]

/-- `bulkOK` with the constant products given: `h₁ = 10^7*H*2^56*L`, `h₂ = 25*10^7*Dk`, `h₃ = 25*10^7*H*lam*2^20`, `h₄ = 150*H*lam*2^56`. -/
noncomputable def bulkK (h₁ : ℤ) (h₂ h₃ h₄ : ℕ) (a : ℤ) (dv : ℕ) (mid rad : ℤ) : Bool :=
  FR.le (Int.ofNat (Nat.add (Nat.add (FR.abs (FR.sub (FR.sub h₁ (FR.mul (Int.ofNat h₂) a)) (FR.mul mid (Int.ofNat h₃)))) (Nat.mul h₂ dv)) h₄))
    (FR.mul rad (Int.ofNat h₃))
theorem bulkK_eq {D : ℕ} {D' : ℤ} (hD : (D:ℤ) = 25*10^7*D') (H lam : ℕ) (L a : ℤ) (dv : ℕ) (mid rad : ℤ) :
    bulkK (10^7*(H:ℤ)*2^56*L) D (25*10^7*H*lam*2^20) (150*H*lam*2^56) a dv mid rad = bulkOK D' H lam L a dv mid rad := by
  have e₃ : ((25*10^7*H*lam*2^20:ℕ):ℤ) = 25*10^7*(H:ℤ)*(lam:ℤ)*2^20 := by push_cast; rfl
  have e₄ : ((150*H*lam*2^56:ℕ):ℤ) = 150*(H:ℤ)*(lam:ℤ)*2^56 := by push_cast; rfl
  unfold bulkK bulkOK
  rw [FR.le_eq]
  simp only [FR.sub_eq,FR.mul_eq,FR.abs_eq,FR.nadd,FR.nmul,FR.iofn,Nat.cast_add,Nat.cast_mul D dv,Int.natCast_natAbs,e₃,e₄,hD]
theorem Dk_lit : ((332306998946228968225951765070086144000000000000000000000:ℕ):ℤ) = 25*10^7*Dk := by norm_num [Dk]
/-- Data of a column at a cell: number, accumulated entry, constants of the test. -/
structure Col where
  c : ℕ
  P : List Q
  r₁ : ℕ
  r₂ : ℕ
  h₁ : ℤ
  h₃ : ℕ
  h₄ : ℕ
noncomputable def listK {α : Type} (l : List Q) : (List Q → α) → α :=
  List.rec (motive := fun _ => (List Q → α) → α) (fun g => g []) (fun x _ ih g => x.fc fun y => ih fun t => g (y::t)) l
theorem listK_eq {α : Type} (l : List Q) (g : List Q → α) : listK l g = g l := by
  induction l generalizing g with
  | nil => rfl
  | cons x l ih =>
    show x.fc (fun y => listK l fun t => g (y::t)) = _
    rw [Q.fc_eq,ih]
def mkCol (H : ℕ) (LI : ℕ → ℤ) (lam : ℕ → ℕ) (acc : ℕ → List Q × ℕ × ℕ) (c : ℕ) : Col :=
  ⟨c,(acc c).1,(acc c).2.1,(acc c).2.2*2^56,10^7*(H:ℤ)*2^56*LI c,25*10^7*H*lam c*2^20,150*H*lam c*2^56⟩
/-- The columns `c, c+1, ..., c+n-1`. -/
noncomputable def colsK {α : Type} (H : ℕ) (LI : ℕ → ℤ) (lam : ℕ → ℕ) (acc : ℕ → List Q × ℕ × ℕ) (n : ℕ) : ℕ → (List Col → α) → α :=
  Nat.rec (motive := fun _ => ℕ → (List Col → α) → α) (fun _ g => g [])
    (fun _ ih c g => Prod.rec (motive := fun _ => α) (fun P r => Prod.rec (motive := fun _ => α) (fun r₁ r₂ =>
      listK P fun P => sN r₁ fun r₁ => sN (Nat.mul r₂ 72057594037927936) fun r₂ => sZ (LI c) fun L => sN (lam c) fun l =>
      sZ (FR.mul (Int.ofNat (Nat.mul (Nat.mul 10000000 H) 72057594037927936)) L) fun h₁ =>
      sN (Nat.mul (Nat.mul (Nat.mul 250000000 H) l) 1048576) fun h₃ => sN (Nat.mul (Nat.mul (Nat.mul 150 H) l) 72057594037927936) fun h₄ =>
      sN (Nat.succ c) fun c' => ih c' fun t => g (⟨c,P,r₁,r₂,h₁,h₃,h₄⟩::t)) r) (acc c)) n
theorem colsK_eq {α : Type} (H : ℕ) (LI : ℕ → ℤ) (lam : ℕ → ℕ) (acc : ℕ → List Q × ℕ × ℕ) (n c : ℕ) (g : List Col → α) :
    colsK H LI lam acc n c g = g ((List.range' c n).map (mkCol H LI lam acc)) := by
  induction n generalizing c g with
  | zero => rfl
  | succ n ih =>
    have e : mkCol H LI lam acc c = ⟨c,(acc c).1,(acc c).2.1,Nat.mul (acc c).2.2 72057594037927936,
        FR.mul (Int.ofNat (Nat.mul (Nat.mul 10000000 H) 72057594037927936)) (LI c),
        Nat.mul (Nat.mul (Nat.mul 250000000 H) (lam c)) 1048576,Nat.mul (Nat.mul (Nat.mul 150 H) (lam c)) 72057594037927936⟩ := by
      unfold mkCol
      rw [FR.mul_eq]
      norm_num [FR.nmul]
    rw [List.range'_succ,List.map_cons,e]
    show (listK (acc c).1 fun P => sN (acc c).2.1 fun r₁ => sN (Nat.mul (acc c).2.2 72057594037927936) fun r₂ => sZ (LI c) fun L => sN (lam c) fun l =>
      sZ (FR.mul (Int.ofNat (Nat.mul (Nat.mul 10000000 H) 72057594037927936)) L) fun h₁ =>
      sN (Nat.mul (Nat.mul (Nat.mul 250000000 H) l) 1048576) fun h₃ => sN (Nat.mul (Nat.mul (Nat.mul 150 H) l) 72057594037927936) fun h₄ =>
      sN (Nat.succ c) fun c' => colsK H LI lam acc n c' fun t => g (⟨c,P,r₁,r₂,h₁,h₃,h₄⟩::t)) = _
    simp only [listK_eq,sN_eq,sZ_eq,ih]
    try rfl
theorem pad_dev (A : Q) (n : ℕ) : (A.pad n).dev = A.w+A.z+(A.r+n) := rfl
theorem pad_a (A : Q) (n : ℕ) : (A.pad n).a = A.a := rfl
/-- One column at a site. -/
noncomputable def colK (h₂ : ℕ) (K : Pre) (N : ℕ) (V : List Q) (E : ℕ) (u ρ : List ℤ) (C : Col) : Bool :=
  Col.rec (motive := fun _ => Bool) (fun c P r₁ r₂ h₁ h₃ h₄ => Bool.and (Nat.beq P.length N)
    (dotK P V zeroQ fun A => tidyK K A fun A => qK A fun a _ _ w z r =>
      sZ (FR.shr a 56) fun a => sN (Nat.add (Nat.shiftRight (Nat.add (Nat.add w z) (Nat.add r (Nat.add (Nat.mul r₁ E) r₂))) 56) 2) fun d =>
      bulkK h₁ h₂ h₃ h₄ a d (Rec.atD u c) (Rec.atD ρ c))) C
set_option maxRecDepth 20000 in
theorem colK_eq {h₂ : ℕ} (hD : (h₂:ℤ) = 25*10^7*Dk) (P : Panel) (N : ℕ) (V : List Q) (E : ℕ) (LI : ℕ → ℤ) (lam : ℕ → ℕ) (acc : ℕ → List Q × ℕ × ℕ) (z : Rec.Site) (c : ℕ) :
    colK h₂ (pre P.S) N V E z.u z.ρ (mkCol P.H LI lam acc c) =
      (Nat.beq (acc c).1.length N && colT P.S P.H (acc c) V E (LI c) (lam c) (Rec.atD z.u c) (Rec.atD z.ρ c)) := by
  unfold mkCol colT colQ
  obtain ⟨r₂,h_r₂⟩ : ∃ z, z = (acc c).2.2*2^56 := ⟨_,rfl⟩
  set_option simprocs false in simp only [← h_r₂]
  rw [pad_dev,pad_a]
  obtain ⟨h₃,h_h₃⟩ : ∃ z, z = 25*10^7*P.H*lam c*2^20 := ⟨_,rfl⟩
  set_option simprocs false in simp only [← h_h₃]
  have hd := h_h₃.symm
  obtain ⟨h₄,h_h₄⟩ : ∃ z, z = 150*P.H*lam c*2^56 := ⟨_,rfl⟩
  set_option simprocs false in simp only [← h_h₄]
  have he := h_h₄.symm
  obtain ⟨h₁,h_h₁⟩ : ∃ z, z = 10^7*(P.H:ℤ)*2^56*LI c := ⟨_,rfl⟩
  set_option simprocs false in simp only [← h_h₁]
  have hf := h_h₁.symm
  unfold colK
  simp only [dotK_eq,tidyK_eq,qK_eq,sN_eq,sZ_eq]
  rw [←bulkK_eq hD,FR.shr_eq,hd,he,hf]
  simp only [FR.nadd,FR.nmul,FR.nshr]
  try rfl
/-- All columns at a site; `B` a literal. -/
noncomputable def siteK (h₂ : ℕ) (K : Pre) (S : Shape) (N : ℕ) (Cs : List Col) (B : Q) (z : Rec.Site) : Bool :=
  (FR.times (Int.ofNat 4) B).fc fun y => (FR.gexp S (FR.sq S B)).fc fun E => sN (FR.mag E) fun e =>
  powsK K y N E fun V => Rec.Site.rec (motive := fun _ => Bool) (fun _ _ u ρ =>
    List.rec (motive := fun _ => Bool) true (fun C _ ih => Bool.and (colK h₂ K N V e u ρ C) ih) Cs) z
theorem siteK_eq {h₂ : ℕ} (hD : (h₂:ℤ) = 25*10^7*Dk) {P : Panel} (hS : P.S.Fits) (N n : ℕ) (LI : ℕ → ℤ) (lam : ℕ → ℕ) (acc : ℕ → List Q × ℕ × ℕ) (B : Q) (z : Rec.Site) :
    siteK h₂ (pre P.S) P.S N ((List.range' 0 n).map (mkCol P.H LI lam acc)) B z = siteN P N n LI lam acc B z := by
  obtain ⟨zm,zd,u,ρ⟩ := z
  unfold siteK siteN
  simp only [Q.fc_eq,sN_eq,powsK_eq hS,FR.times_eq,FR.gexp_eq,FR.sq_eq,FR.mag_eq]
  rw [List.range_eq_range']
  have key : ∀ l : List ℕ, List.rec (motive := fun _ => Bool) true (fun C _ ih => Bool.and (colK h₂ (pre P.S) N
      (P.S.pows (B.times (Int.ofNat 4)) N (P.S.gexp (P.S.sq B))) (P.S.gexp (P.S.sq B)).mag u ρ C) ih) (l.map (mkCol P.H LI lam acc)) =
      l.all fun c => Nat.beq (acc c).1.length N &&
        colT P.S P.H (acc c) (P.S.pows (B.times 4) N (P.S.gexp (P.S.sq B))) (P.S.gexp (P.S.sq B)).mag (LI c) (lam c) (Rec.atD u c) (Rec.atD ρ c) := by
    intro l
    induction l with
    | nil => rfl
    | cons c l ih =>
      rw [List.all_cons,←ih,←colK_eq hD P N _ _ LI lam acc ⟨zm,zd,u,ρ⟩ c]
      rfl
  exact key _
end W10
