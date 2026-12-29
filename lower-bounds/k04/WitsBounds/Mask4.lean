module
public import WitsBounds.Vec4
public import WitsBounds.Z4CpScat
@[expose] public section
/- Kaiqing Zhang, AI-assisted. The page programs with masks in place of
   remainders of long numbers. Each program equals the original one. -/
namespace ContactsV3.Row.Compact4
open Four.Row

theorem m16 (x : Nat) : Nat.land x 0xffff = Nat.mod x 65536 := Nat.and_two_pow_sub_one_eq_mod x 16
theorem m18 (x : Nat) : Nat.land x 0x3ffff = Nat.mod x 0x40000 := Nat.and_two_pow_sub_one_eq_mod x 18
theorem m56 (x : Nat) : Nat.land x 0xffffffffffffff = Nat.mod x 0x100000000000000 :=
  Nat.and_two_pow_sub_one_eq_mod x 56
theorem m128 (x : Nat) : Nat.land x 0xffffffffffffffffffffffffffffffff = Nat.mod x 0x100000000000000000000000000000000 :=
  Nat.and_two_pow_sub_one_eq_mod x 128
theorem m168 (x : Nat) : Nat.land x 0xffffffffffffffffffffffffffffffffffffffffff = Nat.mod x 0x1000000000000000000000000000000000000000000 :=
  Nat.and_two_pow_sub_one_eq_mod x 168
set_option exponentiation.threshold 400 in
theorem m320 (x : Nat) : Nat.land x 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff = Nat.mod x 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  Nat.and_two_pow_sub_one_eq_mod x 320

abbrev pthF (r : Nat) : Nat := Nat.land r 0xffffffffffffffffffffffffffffffff
theorem pthF_eq (r : Nat) : pthF r = pth r := m128 r
noncomputable abbrev PT.rdF (t : PT) (k : Nat) : Nat := Nat.land (t.get k) 0xffffffffffffffffffffffffffffffffffffffffff
theorem PT.rdF_eq (t : PT) (k : Nat) : t.rdF k = t.rd k := m168 _
noncomputable def srunF (obs mul T N nr : Nat) (fuel : Nat) : Nat → Nat → SStk → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → SStk → Bool) (fun _ e _ => Nat.ble nr e)
    (fun _ ih t e st =>
      (fun rc => sbody obs mul ih t e (Nat.land (Nat.shiftRight T (Nat.mul 16 t)) 0xffff) (pthF rc) (vl rc) st)
      (Nat.land (Nat.shiftRight N (Nat.mul 168 e)) 0xffffffffffffffffffffffffffffffffffffffffff)) fuel
theorem srunF_eq (obs mul T N nr fuel : Nat) : srunF obs mul T N nr fuel = srun obs mul T N nr fuel := by
  unfold srunF srun
  simp only [m16, m168, pthF_eq]

noncomputable def spageF (obs mul T N nr fuel : Nat) (ps : List Nat) (fs : List Blk) : Bool :=
  andB (Nat.blt N (Nat.pow 2 (Nat.mul 168 nr)))
    (srunF obs mul T N nr fuel 0 0 (.push 0 0 0 0 22 0 ps fs .nil))
theorem spageF_eq (obs mul T N nr fuel : Nat) (ps : List Nat) (fs : List Blk) :
    spageF obs mul T N nr fuel ps fs = spageOK obs mul T N nr fuel ps fs := by
  unfold spageF spageOK
  rw [srunF_eq]

namespace Vec
noncomputable abbrev YT4.rdF (t : YT4) (k : Nat) : Nat := Nat.land (t.get k) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
theorem YT4.rdF_eq (t : YT4) (k : Nat) : t.rdF k = t.rd k := m320 _

section
variable (YT : YT4) (ST : PT) (star KF ON T : Nat)

noncomputable abbrev shortF (p dep a m r ry rs : Nat) : Bool :=
  andB (Nat.beq (pthF ry) (Nat.mod (Nat.add (Nat.mul 256 p) (Nat.succ a)) (Nat.pow 256 r)))
  (andB (Nat.beq (pthF rs) (Nat.mod (Nat.sub (Nat.add KF (Nat.mul a ON)) p) (Nat.pow 2 (Nat.mul 8 m))))
  (andB (Nat.ble m dep) (Nat.blt a star)))
theorem shortF_eq (p dep a m r ry rs : Nat) :
    shortF star KF ON p dep a m r ry rs = shortOK star KF ON p dep a m r ry rs := by
  simp only [shortF, shortOK, pthF_eq]

noncomputable def vusesF (p dep R : Nat) (K : Nat → Nat → Bool) (c : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) K
    (fun _ ih t W =>
      (fun tk =>
        (fun a m ry rs =>
          andB (shortF star KF ON p dep a m (Nat.mod (Nat.shiftRight tk 11) 32) ry rs)
            (ih (Nat.succ t) (Packed4.raise W a (Packed4.Sum.total R a (vl rs) (vl ry)))))
        (Nat.mod tk 64) (Nat.mod (Nat.shiftRight tk 6) 32)
        (YT.rdF (Nat.mod (Nat.shiftRight tk 16) 0x40000)) (ST.rdF (Nat.shiftRight tk 34)))
      (Nat.land (Nat.shiftRight T (Nat.mul 56 t)) 0xffffffffffffff)) c
theorem vusesF_eq (p dep R : Nat) (K : Nat → Nat → Bool) (c : Nat) :
    vusesF YT ST star KF ON T p dep R K c = vuses YT ST star KF ON T p dep R K c := by
  unfold vusesF vuses
  simp only [m56, YT4.rdF_eq, PT.rdF_eq, shortF_eq]

noncomputable def vbodyF (rows : PT) (d : Nat) (ih : Nat → Nat → Stk → Bool) (e t : Nat)
    (h dep p v : Nat) (st : Stk) : Bool :=
  Stk.rec (motive := fun _ => Bool) false
    (fun pp ep Wp Rp s _ =>
      andB (Nat.beq (Nat.mod p (Nat.pow 2 ep)) pp)
      (andB (Nat.ble ep (Nat.mul 8 dep))
      (andB (Nat.ble dep 16)
      (andB (Nat.ble (Nat.pow 2 (Nat.mul 8 dep)) (Nat.succ (Nat.mul 256 p)))
      (andB (Nat.blt p (Nat.pow 2 (Nat.mul 8 dep)))
      (Nat.rec (motive := fun _ => Bool)
        (vusesF YT ST star KF ON T p dep Rp
          (fun t W => andB (Packed4.Compare.above 48 W v)
            (ih (Nat.succ e) t (.push p (Nat.mul 8 dep) W Rp (.push pp ep Wp Rp s))))
          (Nat.shiftRight h 11) (Nat.succ t) Wp)
        (fun _ _ =>
          andB (Nat.beq dep 1)
            (vusesF YT ST star KF ON T p dep (rows.get (Nat.pred p))
            (fun t W => andB (Packed4.Compare.above 48 W v)
              (ih (Nat.succ e) t (.push p (Nat.mul 8 dep) W (rows.get (Nat.pred p)) (.push pp ep Wp Rp s))))
            (Nat.shiftRight h 11) (Nat.succ t) (Packed4.Sum.blocked Wp (Nat.sub (Nat.pred p) d))))
        (Nat.mod (Nat.shiftRight h 10) 2)))))))
    st
theorem vbodyF_eq (rows : PT) (d : Nat) (ih : Nat → Nat → Stk → Bool) (e t h dep p v : Nat) (st : Stk) :
    vbodyF YT ST star KF ON T rows d ih e t h dep p v st = vbody YT ST star KF ON T rows d ih e t h dep p v st := by
  unfold vbodyF vbody
  simp only [vusesF_eq]

noncomputable def vnodesF (rows : PT) (d N : Nat) (fuel : Nat) : Nat → Nat → Stk → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Stk → Bool) (fun _ _ _ => true)
    (fun _ ih e t st =>
      (fun h rc => vbodyF YT ST star KF ON T rows d ih e t h (Nat.mod (Nat.shiftRight h 5) 32)
          (pthF rc) (vl rc) (Stk.pop (Nat.mod h 32) st))
        (Nat.land (Nat.shiftRight T (Nat.mul 56 t)) 0xffffffffffffff)
        (Nat.land (Nat.shiftRight N (Nat.mul 320 e)) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)) fuel
theorem vnodesF_eq (rows : PT) (d N fuel : Nat) :
    vnodesF YT ST star KF ON T rows d N fuel = vnodes YT ST star KF ON T rows d N fuel := by
  unfold vnodesF vnodes
  simp only [m56, m320, pthF_eq, vbodyF_eq]
end

noncomputable def vPageF (YT : YT4) (ST rows : PT) (star KF ON d vs y T N n : Nat) : Bool :=
  andB (Nat.beq (pthF (YT.rdF y)) 0)
  (andB (Nat.blt N (Nat.pow 2 (Nat.mul 320 n)))
    (vnodesF YT ST star KF ON T rows d N n 0 0
      (.push 0 0 (Packed4.raise 0 47 vs) (rows.get 47) .nil)))
theorem vPageF_eq (YT : YT4) (ST rows : PT) (star KF ON d vs y T N n : Nat) :
    vPageF YT ST rows star KF ON d vs y T N n = vPage YT ST rows star KF ON d vs y T N n := by
  unfold vPageF vPage
  rw [vnodesF_eq, pthF_eq, YT4.rdF_eq]
end Vec
end ContactsV3.Row.Compact4

/- Kaiqing Zhang, AI-assisted. Extract slices by masking. -/
namespace ContactsV3.Row.Compact4
abbrev joinMask (w a c r : Nat) : Nat :=
  Nat.add (Nat.land (Nat.shiftRight w (Nat.mul 168 a)) (Nat.sub (Nat.pow 2 (Nat.mul 168 c)) 1)) (Nat.shiftLeft r (Nat.mul 168 c))

theorem AllR.joinMask {Q : Nat → Nat → Prop} {w r : Nat} (a c : Nat) (h : AllR Q (.leaf w))
    (h' : AllR Q (.leaf r)) : AllR Q (.leaf (joinMask w a c r)) := by
  unfold ContactsV3.Row.Compact4.joinMask
  rw [show ∀ n k, Nat.land n (Nat.sub (Nat.pow 2 k) 1) = Nat.mod n (Nat.pow 2 k) from fun n k => Nat.and_two_pow_sub_one_eq_mod n k]
  exact AllR.join a c h h'
end ContactsV3.Row.Compact4

namespace ContactsV3.Row.Compact4.Vec
abbrev joinMask4 (w a c r : Nat) : Nat :=
  Nat.add (Nat.land (Nat.shiftRight w (Nat.mul 320 a)) (Nat.sub (Nat.pow 2 (Nat.mul 320 c)) 1)) (Nat.shiftLeft r (Nat.mul 320 c))

set_option exponentiation.threshold 320 in
theorem AllY.joinMask {Q : Nat → Nat → Prop} {w r : Nat} (a c : Nat) (h : AllY Q (.leaf w))
    (h' : AllY Q (.leaf r)) : AllY Q (.leaf (joinMask4 w a c r)) := by
  unfold joinMask4
  rw [show ∀ n k, Nat.land n (Nat.sub (Nat.pow 2 k) 1) = Nat.mod n (Nat.pow 2 k) from fun n k => Nat.and_two_pow_sub_one_eq_mod n k]
  exact AllY.join a c h h'
end ContactsV3.Row.Compact4.Vec

