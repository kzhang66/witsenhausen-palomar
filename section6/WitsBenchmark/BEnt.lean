/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14GeoBareBands
public import WitsBenchmark.FW3

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000
/-! Fast form of `entryTest` (V14GeoBareEntry). -/
namespace Wits.Gaussian.V14.Geo.Bare.Fast
open Wits.Gaussian.V14.P1B94.Isolated.Fast
noncomputable section
def bandF (n : Nat) : Nat := (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec band42 band41 (Nat.ble n 167)) (Bool.rec band40 band39 (Nat.ble n 159)) (Nat.ble n 163)) (Bool.rec (Bool.rec band38 band37 (Nat.ble n 151)) band36 (Nat.ble n 147)) (Nat.ble n 155)) (Bool.rec (Bool.rec (Bool.rec band35 band34 (Nat.ble n 139)) band33 (Nat.ble n 135)) (Bool.rec (Bool.rec bandPlus131 bandPlus130 (Nat.ble n 130)) bandPlus129 (Nat.ble n 129)) (Nat.ble n 131)) (Nat.ble n 143)) (Bool.rec (Bool.rec (Bool.rec (Bool.rec band32 bandPlus127 (Nat.ble n 127)) (Bool.rec bandPlus126 bandPlus125 (Nat.ble n 125)) (Nat.ble n 126)) (Bool.rec (Bool.rec band31 bandPlus123 (Nat.ble n 123)) bandPlus122 (Nat.ble n 122)) (Nat.ble n 124)) (Bool.rec (Bool.rec (Bool.rec bandPlus121 band30 (Nat.ble n 120)) band29 (Nat.ble n 119)) (Bool.rec (Bool.rec band28 band27 (Nat.ble n 111)) band26 (Nat.ble n 107)) (Nat.ble n 115)) (Nat.ble n 121)) (Nat.ble n 128)) (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec band25 band24 (Nat.ble n 99)) (Bool.rec band23 band22 (Nat.ble n 91)) (Nat.ble n 95)) (Bool.rec (Bool.rec band21 band20 (Nat.ble n 83)) band19 (Nat.ble n 79)) (Nat.ble n 87)) (Bool.rec (Bool.rec (Bool.rec band18 band17 (Nat.ble n 71)) band16 (Nat.ble n 67)) (Bool.rec (Bool.rec band15 band14 (Nat.ble n 59)) band13 (Nat.ble n 55)) (Nat.ble n 63)) (Nat.ble n 75)) (Bool.rec (Bool.rec (Bool.rec (Bool.rec band12 band11 (Nat.ble n 47)) (Bool.rec band10 band9 (Nat.ble n 39)) (Nat.ble n 43)) (Bool.rec (Bool.rec band8 band7 (Nat.ble n 31)) band6 (Nat.ble n 27)) (Nat.ble n 35)) (Bool.rec (Bool.rec (Bool.rec band5 band4 (Nat.ble n 19)) band3 (Nat.ble n 15)) (Bool.rec (Bool.rec band2 band1 (Nat.ble n 7)) band0 (Nat.ble n 3)) (Nat.ble n 11)) (Nat.ble n 23)) (Nat.ble n 51)) (Nat.ble n 103))
def maxF (a b : Nat) : Nat := Nat.add a (Nat.sub b a)
def sheetU (d : Nat) : Nat :=
  Nat.land (Nat.shiftRight (pickF (Nat.div d 1000)) (Nat.mul 100 (Nat.mod d 1000))) 1125899906842623
def permF (L Y A P C : Nat) : Bool :=
  both (Nat.ble 1 C) (both (Nat.ble (Nat.add A P) (Nat.div (Nat.mul L P) 1000)) (Nat.ble (Nat.mul 400000 (Nat.add A P)) (Nat.mul (Nat.mul Y L) P)))
def cellR (U A P D : Nat) (p : Bool) : Nat :=
  Nat.succ (Nat.div (Nat.mul (Nat.mul (Bool.rec (Nat.mul (Nat.add U 1242) (Nat.add U 1242)) (Nat.mul U U) p) A) D) (Nat.mul 4000000 (Nat.add A P)))
def cellS (L U Y Q A C D : Nat) : Nat := cellR U A (Nat.mul Q D) D (permF L Y A (Nat.mul Q C) C)
def cellT (L U Y Q A : Nat) : Nat := cellS L U Y Q A
  (sheetF (maxF (Nat.sub (Nat.mul 20 Y) L) (Nat.sub U (Nat.mul 20 (Nat.succ Y)))))
  (sheetU (maxF (Nat.sub (Nat.mul 20 Y) U) (Nat.sub L (Nat.mul 20 (Nat.succ Y)))))
def innerF (L U Q W n : Nat) : Nat :=
  Nat.rec 0 (fun i v => Nat.add v (cellT L U (Nat.add 150 (Nat.add i 60)) Q (wordF W (Nat.add i 60)))) n
def widthF (a b : Nat) : Nat := Nat.sub (Nat.add (quantF a) 10) (quantF b)
def s40F (i j k : Nat) : Nat := Nat.add (Nat.mul 4 (Nat.succ i)) (minF (Nat.mul 4 k) (Nat.succ j))
def feesF (i j n : Nat) : Nat := Nat.rec 0 (fun k v => Nat.add v (Nat.mul (widthF (s40F i j k) (s40F i j (Nat.succ k))) (bandF (minF (Nat.mul 4 (Nat.succ k)) (Nat.succ j))))) n
def packF (i j : Nat) : Nat :=
  Nat.add (Nat.add (Nat.mul 150000000000000000 oldBand) (Nat.mul (widthF (Nat.sub (Nat.mul 4 (Nat.succ i)) 164) (Nat.mul 4 (Nat.succ i))) band0)) (feesF i j 42)
def lowF' (L U n : Nat) : Nat := Nat.rec 0 (fun i v => Nat.add v (Nat.succ (Nat.div (Nat.mul (Nat.mul (Nat.add U 1242) (Nat.add U 1242))
  (sheetU (maxF (Nat.sub (Nat.mul 20 (Nat.add 150 (Nat.add (Nat.mul 5 i) 4))) U) (Nat.sub L (Nat.mul 20 (Nat.succ (Nat.add 150 (Nat.add (Nat.mul 5 i) 4)))))))) 4000000))) n
def highF' (U Q A : Nat) : Nat := Nat.succ (Nat.div (Nat.mul (Nat.mul (Nat.add U 1242) (Nat.add U 1242)) A) (Nat.mul 4000000 Q))
def farF (U Q W n : Nat) : Nat := Nat.rec 0 (fun i v => Nat.add v (highF' U Q (wordF W (Nat.add 410 (Nat.mul 10 i))))) n
def chargeF (L U Q W : Nat) : Nat :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 5 (lowF' L U 12)) (innerF L U Q W 350)) (Nat.mul 10 (farF U Q W 30))) (Nat.mul 540 (highF' U Q (wordF W 710))))
    (Nat.mul 80000 (Nat.add (bellUpper (Nat.mul 50 (Nat.sub L 3000))) (bellUpper (Nat.mul 50 (Nat.sub 28000 U)))))
def billsF (i j I J s : Nat) : Nat := chargeF (signalN i j) (signalN I J) (quantF (Nat.add (Nat.mul 4 (Nat.succ I)) (Nat.succ s))) (packF I s)
def entryG (i j I J s c : Nat) : Bool :=
  Nat.beq (Nat.add (boxStage i j I J) (billsF i j I J s)) c
def entryF (k : Nat) : Bool :=
  entryG (entryA k) (entryQ k) (entryHighA k) (entryHighQ k) (stretch (entryHighQ k)) (entryCost k)
end
theorem band_tab : ∀ n : Fin 172, bandF n.val = extraBook n.val := by decide +kernel
theorem maxF_eq (a b : Nat) : maxF a b = max a b := by show a+(b-a) = _; omega
theorem sheetU_eq (d : Nat) : sheetU d = sheetUp d := by
  refine (land_mask _ 50).trans ?_
  rw [pick_eq]
  rfl
theorem perm_eq (L Y Q A C : Nat) : permF L Y A (Nat.mul Q C) C = permit L Y Q A C := by
  unfold permF permit
  simp only [both_eq,ble_dec,Bool.decide_and]
  rfl
theorem cell_eq (L U Y Q A : Nat) : cellT L U Y Q A = boxBill L U Y Q A := by
  unfold cellT cellS
  rw [maxF_eq,maxF_eq,sheet_eq,sheetU_eq,perm_eq]
  unfold cellR boxBill
  show _ = natUp ((if permit L Y Q A (sheetLo (highNoise L U Y)) then U else U+1242)*(if permit L Y Q A (sheetLo (highNoise L U Y)) then U else U+1242)*A*sheetUp (lowNoise L U Y)) (4000000*(A+Q*sheetUp (lowNoise L U Y)))
  rw [show max (Nat.sub (Nat.mul 20 Y) L) (Nat.sub U (Nat.mul 20 (Nat.succ Y))) = highNoise L U Y from rfl,
    show max (Nat.sub (Nat.mul 20 Y) U) (Nat.sub L (Nat.mul 20 (Nat.succ Y))) = lowNoise L U Y from rfl]
  cases permit L Y Q A (sheetLo (highNoise L U Y)) <;> rfl
theorem inner_eq (L U Q W n : Nat) : innerF L U Q W n = serial (fun n => boxBill L U (sight (n+60)) Q (wordAt W (n+60))) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold serial
    rw [← ih]
    show innerF L U Q W n + cellT L U (sight (n+60)) Q (wordF W (n+60)) = _
    rw [cell_eq,word_eq']
theorem width_eq (a b : Nat) : widthF a b = width40 a b := by unfold widthF; rw [quant_eq,quant_eq]; rfl
theorem s40_eq (i j k : Nat) : s40F i j k = s40 i j k := by unfold s40F; rw [min_eq]; rfl
theorem fees_eq {i j : Nat} (n : Nat) (hn : n ≤ 42) : feesF i j n = serial (fun k => width40 (s40 i j k) (s40 i j (k+1))*extraBook (q40 j (k+1))) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold serial
    rw [← ih (by omega)]
    show feesF i j n + widthF (s40F i j n) (s40F i j (n+1)) * bandF (minF (4*(n+1)) (j+1)) = _
    rw [width_eq,s40_eq,s40_eq,min_eq,band_tab ⟨min (4*(n+1)) (j+1),by omega⟩]
    rfl
theorem pack_eq {i j : Nat} : packF i j = packedFee oldBand extraBook i j := by
  unfold packF packedFee
  rw [fees_eq 42 (Nat.le_refl _),width_eq]
  rfl
theorem low_eq' (L U n : Nat) : lowF' L U n = serial (fun n => lowSlice L U (5*n+4)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold serial
    rw [← ih]
    refine congrArg (Nat.add (lowF' L U n)) ?_
    show Nat.succ (Nat.div (Nat.mul _ (sheetU (maxF _ _))) _) = _
    rw [maxF_eq,sheetU_eq]
    rfl
theorem far_eq (U Q W n : Nat) : farF U Q W n = serial (fun n => highSlice U Q (wordAt W (410+10*n))) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold serial
    rw [← ih]
    refine congrArg (Nat.add (farF U Q W n)) ?_
    show highF' U Q (wordF W (410+10*n)) = _
    rw [word_eq']
    rfl
theorem charge_eq (L U Q W : Nat) : chargeF L U Q W = chargeSlice L U Q W := by
  unfold chargeF chargeSlice innerSlice
  rw [low_eq',inner_eq,far_eq,word_eq']
  rfl
theorem entry_ok {k : Nat} (h : entryF k = true) : entryTest k = true := by
  unfold entryF entryG at h
  rw [beq_iff] at h
  unfold billsF at h
  rw [charge_eq,quant_eq,pack_eq] at h
  exact decide_eq_true h
theorem entries_of {g : Nat → Nat} {n : Nat} (h : allF (fun i => entryF (g i)) n = true) :
    inspectAll (fun x => entryTest (g x)) n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have k := (both_eq _ _).symm.trans h
    rw [Bool.and_eq_true] at k
    unfold inspectAll
    rw [Bool.and_eq_true]
    exact ⟨entry_ok k.1,ih k.2⟩
end Wits.Gaussian.V14.Geo.Bare.Fast
