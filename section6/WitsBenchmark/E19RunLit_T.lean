/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.E19AccV_T

@[expose] public section

/-! Compact stored totals. One natural number holds several packs, one after the other. A pack is stored as a
shift `s`, the constant term, the norms, the remainder, and the digits of the used slots with few bits each;
it stands for `2^s` times the pack with these digits. `segRun` evaluates a segment with `segmentV`, rounds
every pack down to its own multiple of `2^s` and compares; the stored total is then sound (`segRun_sound`).
The decoding itself needs no proof, since the decoded value is compared with the computed one. -/
namespace W19.Cube
open Finset
set_option autoImplicit false
set_option Elab.async false

/-- Layout of a shape: width of a stored pack, position of its digits, their mask, the steps that move the
digits to the slots, and the two offsets of the digits; `cut` is the first bit of the quadratic part. -/
structure Lay where
  wide : ℕ
  dig : ℕ
  mask : ℕ
  steps : List (ℕ × ℕ)
  cut : ℕ
  low : ℕ
  offb : ℕ
  offc : ℕ

/-- Move the digits: every step moves the digits under its mask. -/
noncomputable def spread {α : Type} (l : List (ℕ × ℕ)) (x : ℕ) (k : ℕ → α) : α :=
  List.rec (motive := fun _ => ℕ → α) (fun x => k x)
    (fun p _ ih x => sN (Nat.add x (Nat.mul p.2 (Nat.land x p.1))) ih) l x
/-- The stored pack without its factor, and the exponent of the factor. -/
noncomputable def mant {α : Type} (C : Lay) (n : ℕ) (k : ℕ → Q → α) : α :=
  spread C.steps (Nat.land (Nat.shiftRight n C.dig) C.mask) fun u =>
  sN (Nat.land (Nat.shiftRight n 80) 255) fun s =>
  k s ⟨subZ (Nat.land n 1208925819614629174706175) 604462909807314587353088,subZ (Nat.land u C.low) C.offb,
    subZ (Nat.shiftRight u C.cut) C.offc,Nat.land (Nat.shiftRight n 88) 1099511627775,
    Nat.land (Nat.shiftRight n 128) 1099511627775,Nat.land (Nat.shiftRight n 168) 18446744073709551615⟩
/-- The stored pack. -/
noncomputable def entry (C : Lay) (n : ℕ) : Q :=
  mant C n fun s q => sN (Nat.pow 2 s) fun t =>
    ⟨mulZ (Int.ofNat t) q.a,mulZ (Int.ofNat t) q.b,mulZ (Int.ofNat t) q.c,Nat.mul t q.w,Nat.mul t q.z,Nat.mul t q.r⟩
/-- `k` stored packs. -/
noncomputable def entries (C : Lay) (k n : ℕ) : List Q :=
  Nat.rec (motive := fun _ => ℕ → List Q) (fun _ => []) (fun _ ih n => entry C n :: ih (Nat.shiftRight n C.wide)) k n

/-! ### Rounding -/
/-- `Y` is `X`, rounded down to a multiple of a power of two. -/
def Rnd (S : Shape) (X Y : Q) : Prop := ∃ s ≤ S.F.k, Y = (S.down s X).times (2^s)
theorem mem_rescale {S : Shape} {M : Marks S.L} {e : ℕ} (e' : ℕ) {x : ℝ} {A : Q} (h : Mem S M e x A) :
    Mem S M e' (x*2^e/2^e') A := by
  obtain ⟨f,g,h₀,h₁,h₂,h₃,h₄,h₅⟩ := h.ex
  refine ⟨f,g,h₀,h₁,h₂,h₃,h₄,?_⟩
  rwa [div_mul_cancel₀ _ (by positivity : (2:ℝ)^e' ≠ 0)]
theorem Rnd.mem {S : Shape} {M : Marks S.L} (hS : S.Fits) {x : ℝ} {X Y : Q} (h : Rnd S X Y)
    (hX : Mem S M 56 x X) : Mem S M 56 x Y := by
  obtain ⟨s,hs,rfl⟩ := h
  have h₁ : Mem S M (0+s) (x*2^56/2^(0+s)) X := mem_rescale _ hX
  have h₂ := mem_rescale 56 ((Mem.down hS hs h₁).times (2^s))
  have e : (((2^s:ℤ):ℝ)*(x*2^56/2^(0+s)))*2^0/2^56 = x := by
    push_cast
    rw [zero_add]
    field_simp
  rwa [e] at h₂

noncomputable def beqZ (x y : ℤ) : Bool :=
  Int.rec (motive := fun _ => Bool) (fun m => Int.rec (motive := fun _ => Bool) (fun n => Nat.beq m n) (fun _ => false) y)
    (fun m => Int.rec (motive := fun _ => Bool) (fun _ => false) (fun n => Nat.beq m n) y) x
theorem beqZ_ok {x y : ℤ} (h : beqZ x y = true) : x = y := by
  cases x <;> cases y
  · exact congrArg Int.ofNat (Nat.eq_of_beq_eq_true h)
  · exact Bool.noConfusion h
  · exact Bool.noConfusion h
  · exact congrArg Int.negSucc (Nat.eq_of_beq_eq_true h)
/-- `X`, rounded down, is the stored pack. -/
noncomputable def chk (S : Shape) (C : Lay) (X : Q) (n : ℕ) : Bool :=
  X.fc fun X => mant C n fun s q => and (Nat.ble s 60) ((downL S s X).fc fun Y =>
    and (beqZ Y.a q.a) (and (beqZ Y.b q.b) (and (beqZ Y.c q.c)
      (and (Nat.beq Y.w q.w) (and (Nat.beq Y.z q.z) (Nat.beq Y.r q.r))))))
theorem spread_eq {α : Type} (l : List (ℕ × ℕ)) (x : ℕ) (k : ℕ → α) :
    spread l x k = k (spread l x fun y => y) := by
  induction l generalizing x with
  | nil => rfl
  | cons p l ih =>
    show sN _ (fun y => spread l y k) = k (sN _ fun y => spread l y fun y => y)
    rw [sN_eq,sN_eq,ih]
theorem mant_eq {α : Type} (C : Lay) (n : ℕ) (k : ℕ → Q → α) :
    mant C n k = k (mant C n fun s _ => s) (mant C n fun _ q => q) := by
  unfold mant
  rw [spread_eq,spread_eq _ _ fun u => sN _ fun s => s,spread_eq _ _ fun u => sN _ fun s => (_:Q)]
  simp only [sN_eq]
theorem chk_ok {S : Shape} (hk : 60 ≤ S.F.k) {C : Lay} {X : Q} {n : ℕ} (h : chk S C X n = true) :
    Rnd S X (entry C n) := by
  unfold chk at h
  unfold entry
  rw [Q.fc_eq,mant_eq] at h
  rw [mant_eq]
  revert h
  generalize (mant C n fun s _ => s) = s
  generalize (mant C n fun _ q => q) = q
  intro h
  rw [Q.fc_eq,downL_eq,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    Bool.and_eq_true] at h
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  refine ⟨s,(Nat.le_of_ble_eq_true h₀).trans hk,?_⟩
  have e : ((Int.ofNat (Nat.pow 2 s)):ℤ) = 2^s := by
    show ((2^s:ℕ):ℤ) = 2^s
    push_cast
    rfl
  have e' : ((2:ℤ)^s).natAbs = Nat.pow 2 s := by rw [Int.natAbs_pow]; rfl
  rw [sN_eq,mulZ_eq,mulZ_eq,mulZ_eq,e]
  unfold Q.times
  rw [e',beqZ_ok h₁,beqZ_ok h₂,beqZ_ok h₃,Nat.eq_of_beq_eq_true h₄,Nat.eq_of_beq_eq_true h₅,Nat.eq_of_beq_eq_true h₆]
  rfl

/-! ### Lists -/
noncomputable def chkL (S : Shape) (C : Lay) (l : List Q) (k n : ℕ) : Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool) (fun k _ => Nat.beq k 0)
    (fun X _ ih k n => Nat.rec (motive := fun _ => Bool) false
      (fun k _ => and (chk S C X n) (sN (Nat.shiftRight n C.wide) fun n => ih k n)) k) l k n
theorem chkL_ok {S : Shape} (hk : 60 ≤ S.F.k) {C : Lay} : ∀ {l : List Q} {k n : ℕ}, chkL S C l k n = true →
    List.Forall₂ (Rnd S) l (entries C k n)
  | [],k,n,h => by
    have h' : k = 0 := Nat.eq_of_beq_eq_true h
    subst h'
    exact .nil
  | X::l,0,n,h => Bool.noConfusion h
  | X::l,k+1,n,h => by
    have h' : (chk S C X n && sN (Nat.shiftRight n C.wide) fun n => chkL S C l k n) = true := h
    rw [Bool.and_eq_true,sN_eq] at h'
    exact .cons (chk_ok hk h'.1) (chkL_ok hk h'.2)
noncomputable def allZ {α β : Type} (F : α → β → Bool) (l : List α) (m : List β) : Bool :=
  List.rec (motive := fun _ => List β → Bool) (fun m => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) m)
    (fun a _ ih m => List.rec (motive := fun _ => Bool) false (fun b m _ => and (F a b) (ih m)) m) l m
theorem allZ_ok {α β : Type} {F : α → β → Bool} {R : α → β → Prop} (hF : ∀ a b, F a b = true → R a b) :
    ∀ {l : List α} {m : List β}, allZ F l m = true → List.Forall₂ R l m
  | [],[],_ => .nil
  | [],_::_,h => Bool.noConfusion h
  | _::_,[],h => Bool.noConfusion h
  | a::l,b::m,h => by
    have h' : (F a b && allZ F l m) = true := h
    rw [Bool.and_eq_true] at h'
    exact .cons (hF _ _ h'.1) (allZ_ok hF h'.2)

/-! ### A stored total -/
/-- `site`: for every observed cell and every column the coefficients; `ends`: for every observed end the
prices of the columns and the slope. -/
structure Lit where
  site : List (List ℕ)
  rem : List (List ℕ)
  ends : List ℕ
/-- The total that the literal stands for. -/
noncomputable def Lit.total (C : Lay) (P : Panel) (l : Lit) : Total :=
  ⟨l.site.map fun T => T.map fun n => entries C (P.MT+1) n,l.rem,
    l.ends.map fun n => (entries C P.U n,entry C (n >>> (C.wide*P.U))),true⟩
noncomputable def chkT (C : Lay) (P : Panel) (T : Total) (l : Lit) : Bool :=
  Total.rec (motive := fun _ => Bool) (fun site rem ends ok => and ok
    (and (allZ (fun t s => allZ (fun q n => chkL P.S C q (Nat.succ P.MT) n) t s) site l.site)
    (and (allZ (fun t s => allZ Nat.beq t s) rem l.rem)
      (allZ (fun (e : List Q × Q) n => and (chkL P.S C e.1 P.U n) (sN (Nat.shiftRight n (Nat.mul C.wide P.U)) fun n =>
        chk P.S C e.2 n)) ends l.ends)))) T

theorem fam_map {α β : Type} {n : ℕ} {l : List α} {l' : List β} {R : ℕ → α → Prop} {R' : ℕ → β → Prop}
    {r : α → β → Prop} (h : Fam n l R) (hl : List.Forall₂ r l l') (hr : ∀ i a b, r a b → R i a → R' i b) :
    Fam n l' R' := by
  refine ⟨hl.length_eq ▸ h.1,fun i hi => ?_⟩
  have hi' : i < l.length := hl.length_eq ▸ hi
  exact hr i _ _ (hl.get hi' hi) (h.2 i hi')
theorem forall₂_eq {α : Type} : ∀ {l m : List α}, List.Forall₂ (· = ·) l m → l = m
  | [],[],_ => rfl
  | _::_,_::_,.cons h h' => by rw [h,forall₂_eq h']


end W19.Cube
