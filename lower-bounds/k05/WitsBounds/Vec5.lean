module
public import WitsBounds.YJoin5
public import WitsBounds.VecRaise
public import WitsBounds.VecSum
public import WitsBounds.VecAbove
@[expose] public section
/- Kaiqing Zhang · AI-assisted. Four independent lower bounds in one traversal.
   High bits separate phases. No arithmetic carries across the four cells. -/
namespace ContactsV3.Row.Compact5.Vec
open Four.Row
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem act_prefix (takeY : Nat) {g : Grid} {l : Links} {i a s p v : Nat} {z : List Nat}
    (hz : Hist g z) (ha : a < g.star) (m : Nat) (hm : (z.take m).length ≤ g.limit)
    (hs : s ≤ scatter g i a (z.take m))
    (hp : allowed g a z = true → enc ((a::z).take takeY) = p) (hv : Ob g l (i+1) p v) :
    Act g l i z a (payment g l i a z + s + v) := by
  intro k xs hk L
  cases L with
  | step _ _ _ _ hi _ ok t =>
    have okz := allowed_prefix g a hk ok
    have hh : z.headD 0 ≤ g.d + a := by
      simp [allowed, Nat.ne_of_lt ha] at okz
      simpa using okz
    have H : Hist g ((a::z).take takeY) := (Hist.cons a z ha hh hz).take takeY
    have e : advance g a k = a::k := by simp [advance, Nat.ne_of_lt ha]
    have q : (a::z).take takeY <+: advance g a k := by
      rw [e]
      exact (List.take_prefix _ _).trans ((List.prefix_cons_inj a).mpr hk)
    have h1 := hv _ H (hp okz) _ xs q t
    have h2 := payment_prefix g l i a hk
    have h3 := prefix_le_best (scatter g i a) k (z.take m)
      ((List.take_prefix _ _).trans hk) g.limit hm
    rw [cost]
    omega

/-- The successor can be any prefix. The packed key must match it exactly. -/
noncomputable abbrev shortOK (star KF ON p dep a m r ry rs : Nat) : Bool :=
  andB (Nat.beq (pth ry) (Nat.mod (Nat.add (Nat.mul 256 p) (Nat.succ a)) (Nat.pow 256 r)))
  (andB (Nat.beq (pth rs) (Nat.mod (Nat.sub (Nat.add KF (Nat.mul a ON)) p) (Nat.pow 2 (Nat.mul 8 m))))
  (andB (Nat.ble m dep) (Nat.blt a star)))

section
variable (YT : YT4) (ST : PT) (star KF ON T : Nat)
noncomputable def vuses (p dep R : Nat) (K : Nat → Nat → Bool) (c : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) K
    (fun _ ih t W =>
      (fun tk =>
        (fun a m ry rs =>
          andB (shortOK star KF ON p dep a m (Nat.mod (Nat.shiftRight tk 11) 32) ry rs)
            (ih (Nat.succ t) (Packed4.raise W a (Packed4.Sum.total R a (vl rs) (vl ry)))))
        (Nat.mod tk 64) (Nat.mod (Nat.shiftRight tk 6) 32)
        (YT.rd (Nat.mod (Nat.shiftRight tk 16) 0x40000)) (ST.rd (Nat.shiftRight tk 34)))
      (Nat.mod (Nat.shiftRight T (Nat.mul 56 t)) 0x100000000000000)) c

/-- the work at one history, once its header and record are read -/
noncomputable def vbody (rows : PT) (d : Nat) (ih : Nat → Nat → Stk → Bool) (e t : Nat)
    (h dep p v : Nat) (st : Stk) : Bool :=
  Stk.rec (motive := fun _ => Bool) false
    (fun pp ep Wp Rp s _ =>
      andB (Nat.beq (Nat.mod p (Nat.pow 2 ep)) pp)
      (andB (Nat.ble ep (Nat.mul 8 dep))
      (andB (Nat.ble dep 16)
      (andB (Nat.ble (Nat.pow 2 (Nat.mul 8 dep)) (Nat.succ (Nat.mul 256 p)))
      (andB (Nat.blt p (Nat.pow 2 (Nat.mul 8 dep)))
      (Nat.rec (motive := fun _ => Bool)
        (vuses YT ST star KF ON T p dep Rp
          (fun t W => andB (Packed4.Compare.above 44 W v)
            (ih (Nat.succ e) t (.push p (Nat.mul 8 dep) W Rp (.push pp ep Wp Rp s))))
          (Nat.shiftRight h 11) (Nat.succ t) Wp)
        (fun _ _ =>
          andB (Nat.beq dep 1)
            (vuses YT ST star KF ON T p dep (rows.get (Nat.pred p))
            (fun t W => andB (Packed4.Compare.above 44 W v)
              (ih (Nat.succ e) t (.push p (Nat.mul 8 dep) W (rows.get (Nat.pred p)) (.push pp ep Wp Rp s))))
            (Nat.shiftRight h 11) (Nat.succ t) (Packed4.Sum.blocked Wp (Nat.sub (Nat.pred p) d))))
        (Nat.mod (Nat.shiftRight h 10) 2)))))))
    st

noncomputable def vnodes (rows : PT) (d N : Nat) (fuel : Nat) : Nat → Nat → Stk → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Stk → Bool) (fun _ _ _ => true)
    (fun _ ih e t st =>
      (fun h rc => vbody YT ST star KF ON T rows d ih e t h (Nat.mod (Nat.shiftRight h 5) 32)
          (pth rc) (vl rc) (Stk.pop (Nat.mod h 32) st))
        (Nat.mod (Nat.shiftRight T (Nat.mul 56 t)) 0x100000000000000)
        (Nat.mod (Nat.shiftRight N (Nat.mul 320 e)) 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000)) fuel

theorem vnodes_succ (rows : PT) (d N : Nat) (fuel e t : Nat) (st : Stk) :
    vnodes YT ST star KF ON T rows d N (fuel+1) e t st =
      vbody YT ST star KF ON T rows d (vnodes YT ST star KF ON T rows d N fuel) e t
        (Nat.mod (Nat.shiftRight T (Nat.mul 56 t)) 0x100000000000000)
        (Nat.mod (Nat.shiftRight (Nat.mod (Nat.shiftRight T (Nat.mul 56 t)) 0x100000000000000) 5) 32)
        (pth ((YT4.leaf N).rd e)) (vl ((YT4.leaf N).rd e))
        (Stk.pop (Nat.mod (Nat.mod (Nat.shiftRight T (Nat.mul 56 t)) 0x100000000000000) 32) st) := rfl
end


variable {g : Grid} {l : Links} {i j : Nat}

def Fits (w a b : Nat) : Prop := ∀ r, r < 4 → Packed4.ln w (4*a+r) < 2^b
def VOb (g : Grid) (l : Links) (j i p v : Nat) : Prop :=
  (∀ r, r < 4 → Packed4.ln v r < 2^40) ∧ Ob g l i p (Packed4.ln v j)
theorem VOb.zero (g : Grid) (l : Links) (j i p : Nat) : VOb g l j i p 0 := by
  refine ⟨fun r _ => by simp [Packed4.ln], ?_⟩
  simpa [Packed4.ln] using Ob.zero g l i p

def Good (g : Grid) (l : Links) (j i : Nat) (z : List Nat) (a W : Nat) : Prop :=
  Fits W a 47 ∧ Act g l i z a (Packed4.ln W (4*a+j))
def Paid (g : Grid) (l : Links) (j i : Nat) (z : List Nat) (a R : Nat) : Prop :=
  Fits R a 40 ∧ Packed4.ln R (4*a+j) ≤ payment g l i a z
def VC (g : Grid) (l : Links) (j i : Nat) (z : List Nat) (W : Nat) : Prop :=
  ∀ a, a < 44 → Good g l j i z a W
def VR (g : Grid) (l : Links) (j i : Nat) (z : List Nat) (R : Nat) : Prop :=
  ∀ a, a < g.star → Paid g l j i z a R
def VF (g : Grid) (l : Links) (j i p e W R : Nat) : Prop :=
  ∀ z, Hist g z → enc z % 2^e = p → VC g l j i z W ∧ VR g l j i z R
noncomputable def VS (g : Grid) (l : Links) (j i : Nat) (s : Stk) : Prop :=
  Stk.rec True (fun p e W R _ r => VF g l j i p e W R ∧ r) s
theorem VS.tail {s : Stk} (h : VS g l j i s) : VS g l j i s.tail := by
  cases s with
  | nil => trivial
  | push p e W R s => exact h.2

theorem VS.pop {s : Stk} (n : Nat) (h : VS g l j i s) : VS g l j i (s.pop n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.tail

theorem VS.push {p e W R : Nat} {s : Stk} (h : VF g l j i p e W R) (h' : VS g l j i s) :
    VS g l j i (.push p e W R s) := And.intro h h'


theorem VC.up {z : List Nat} {W a v : Nat} (h : VC g l j i z W) (hj : j < 4)
    (ha : a < 44) (hv : ∀ r, r < 4 → Packed4.ln v r < 2^47)
    (act : Act g l i z a (Packed4.ln v j)) : VC g l j i z (Packed4.raise W a v) := by
  have eq := Packed4.raise_eq W a v
    (fun r => if hr : r < 4 then Or.inl ((h a ha).1 r hr) else Or.inr (Nat.le_of_not_lt hr))
    (fun r => if hr : r < 4 then Or.inl (hv r hr) else Or.inr (Nat.le_of_not_lt hr))
  intro b hb
  refine ⟨?_,?_⟩
  · intro r hr
    rw [eq b r hr]
    have := (h b hb).1 r hr
    have := hv r hr
    split <;> omega
  · rw [eq b j hj]
    split
    next e => subst b; exact ((h a ha).2).max act
    next => exact (h b hb).2

theorem tall {W v : Nat} (h : Packed4.Compare.above 44 W v = true) :
    ∀ r, r < 4 → Packed4.ln v r < 2^40 := (Packed4.Compare.above_bounds h).2

theorem vuses_sound (hj : j < 4) {YT : YT4} {ST : PT} {star KF ON d T p dep R : Nat} (C : Const g star KF ON d)
    (hY : AllY (VOb g l j (i+1)) YT) (hS : AllR (SOb g i) ST) {z : List Nat} (hz : Hist g z)
    (hp : enc z = p) (hd : z.length = dep) (h16 : dep ≤ 16)
    (hR : VR g l j i z R)
    (K : Nat → Nat → Bool) (Q : Prop) (hK : ∀ t W, VC g l j i z W → K t W = true → Q) (c : Nat) :
    ∀ t W, VC g l j i z W → vuses YT ST star KF ON T p dep R K c t W = true → Q := by
  induction c with
  | zero => intro t W hW h; exact hK t W hW h
  | succ c ih =>
    intro t W hW h
    unfold vuses at h
    dsimp only at h
    generalize Nat.mod (Nat.shiftRight T (Nat.mul 56 t)) 0x100000000000000 = tk at h
    generalize Nat.mod tk 64 = a at h
    generalize Nat.mod (Nat.shiftRight tk 6) 32 = m at h
    generalize Nat.mod (Nat.shiftRight tk 16) 0x40000 = y at h
    generalize Nat.shiftRight tk 34 = s at h
    generalize Nat.mod (Nat.shiftRight tk 11) 32 = takeY at h
    obtain ⟨h1,h2⟩ := andB_iff.mp h
    obtain ⟨c1,h1⟩ := andB_iff.mp h1
    obtain ⟨c2,h1⟩ := andB_iff.mp h1
    obtain ⟨c3,c4⟩ := andB_iff.mp h1
    have c1 := Nat.eq_of_beq_eq_true c1
    have c2 := Nat.eq_of_beq_eq_true c2
    have c3 : m ≤ dep := Nat.ble_eq.mp c3
    have c4 : a < g.star := C.star ▸ (Nat.ble_eq.mp c4 : a < star)

    have b1 := (hY y).1
    have b2 := vl_lt ST s
    have b3 := (hR a c4).1
    have value : ∀ r, r < 4 → Packed4.ln (Packed4.Sum.total R a (vl (ST.rd s)) (vl (YT.rd y))) r = Packed4.ln R (4*a+r) + vl (ST.rd s) + Packed4.ln (vl (YT.rd y)) r := Packed4.Sum.total_eq R a _ _ b3 b2 b1
    have small : ∀ r, r < 4 → Packed4.ln (Packed4.Sum.total R a (vl (ST.rd s)) (vl (YT.rd y))) r < 2^47 := by
      intro r hr
      rw [value r hr]
      have e1 := b1 r hr
      have e2 := b3 r hr
      change Packed4.ln R (4*a+r) < 2^40 at e2
      omega
    have sa : a < 44 := by have := C.s55; omega
    refine ih _ _ (hW.up hj sa small ?_) h2
    rw [value j hj]
    have lt (x) (hx : x ∈ z) : x < 255 := by have := hz.lt x hx; have := C.s55; omega
    by_cases hal : allowed g a z = true
    · have hh : z.headD 0 ≤ g.d + a := by
        simp [allowed, Nat.ne_of_lt c4] at hal
        simpa using hal
      have hlen : (z.take m).length ≤ 16 := by rw [List.length_take]; omega
      have dl := C.dle
      have s5 := C.s55
      have sc : vl (ST.rd s) ≤ scatter g i a (z.take m) := by
        refine hS s a _ c4 hlen ?_
        rw [gap_word a hz (by omega) hh (by omega) m (by omega) (by omega), c2, hp, top_add g.d a 16 1]
        rw [C.KF, C.ON, show (256:Nat)^m = 2^(8*m) by rw [Nat.pow_mul]]
        rfl
      have pt : enc ((a::z).take takeY) = pth (YT.rd y) := by
        rw [enc_take (a::z) (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · omega
          · exact lt x hx), enc, hp, c1]
        change _ = (256*p+(a+1)) % 256^takeY
        rw [Nat.add_comm]
      have st := act_prefix takeY (l := l) hz c4 m (Nat.le_trans hlen C.lim) sc (fun _ => pt) (hY y).2
      exact st.le (by have := (hR a c4).2; omega)
    · exact Act.blocked (by simpa using hal)

theorem vuses_reach {YT : YT4} {ST : PT} {star KF ON T p dep R : Nat} (K : Nat → Nat → Bool) (c : Nat) :
    ∀ t W, vuses YT ST star KF ON T p dep R K c t W = true → ∃ t W, K t W = true := by
  induction c with
  | zero => intro t W h; exact ⟨t,W,h⟩
  | succ c ih =>
    intro t W h
    unfold vuses at h
    dsimp only at h
    generalize Nat.mod (Nat.shiftRight T (Nat.mul 56 t)) 0x100000000000000 = tk at h
    generalize YT.rd _ = u at h
    generalize ST.rd _ = w at h
    generalize Nat.mod tk 64 = a at h
    generalize Nat.mod (Nat.shiftRight tk 6) 32 = m at h
    exact ih _ _ (andB_iff.mp h).2


def VRows (g : Grid) (l : Links) (j i : Nat) (rows : PT) : Prop :=
  (∀ x, x < g.star → VR g l j i [x] (rows.get x)) ∧ VR g l j i [] (rows.get 43)
def fitCheck (w a : Nat) := upto (fun r => Nat.blt (Packed4.ln w (4*a+r)) (2^40)) 4
noncomputable def payCheck (g : Grid) (l : Links) (j i : Nat) (z : List Nat) (R : Nat) :=
  upto (fun a => fitCheck R a && Nat.ble (Packed4.ln R (4*a+j)) (payment g l i a z)) g.star
noncomputable def vRowsCheck (g : Grid) (l : Links) (j i : Nat) (rows : PT) : Bool :=
  upto (fun x => payCheck g l j i [x] (rows.get x)) g.star && payCheck g l j i [] (rows.get 43)
theorem vr_ok {rows : PT} (h : vRowsCheck g l j i rows = true) : VRows g l j i rows := by
  have good (z R) (r : payCheck g l j i z R = true) : VR g l j i z R := by
    intro a ha
    obtain ⟨f,e⟩ := Bool.and_eq_true _ _ |>.mp (upto_spec r a ha)
    exact ⟨fun b hb => le_of_blt (upto_spec f b hb), Nat.le_of_ble_eq_true e⟩
  unfold vRowsCheck at h
  rw [Bool.and_eq_true] at h
  exact ⟨fun x hx => good _ _ (upto_spec h.1 x hx),good _ _ h.2⟩

theorem vnodes_sound (hj : j < 4) {YT : YT4} {ST rows : PT} {star KF ON T d N : Nat} (C : Const g star KF ON d)
    (hi : i < g.n)
    (hY : AllY (VOb g l j (i+1)) YT) (hS : AllR (SOb g i) ST) (hrow : VRows g l j i rows)
    (fuel : Nat) : ∀ e t st, VS g l j i st →
      vnodes YT ST star KF ON T rows d N fuel e t st = true →
      ∀ k, e ≤ k → k < e+fuel → VOb g l j i (pth ((YT4.leaf N).rd k)) (vl ((YT4.leaf N).rd k)) := by
  induction fuel with
  | zero => intro e t st _ _ k h1 h2; omega
  | succ fuel ih =>
    intro e t st hst h
    rw [vnodes_succ] at h
    generalize hrc : (YT4.leaf N).rd e = rc at h
    generalize Nat.mod (Nat.shiftRight T (Nat.mul 56 t)) 0x100000000000000 = hd at h
    generalize Nat.mod (Nat.shiftRight hd 5) 32 = dep at h
    have hpop := hst.pop (Nat.mod hd 32)
    generalize Stk.pop (Nat.mod hd 32) st = st' at h hpop
    cases st' with
    | nil => cases h
    | push pp ep Wp Rp s =>
      unfold vbody at h
      dsimp only at h
      obtain ⟨c1,h⟩ := andB_iff.mp h
      obtain ⟨c2,h⟩ := andB_iff.mp h
      obtain ⟨c3,h⟩ := andB_iff.mp h
      obtain ⟨c4,h⟩ := andB_iff.mp h
      obtain ⟨c5,h⟩ := andB_iff.mp h
      generalize hpe : pth rc = p at *
      generalize hve : vl rc = v at *
      have c1 : p % 2^ep = pp := Nat.eq_of_beq_eq_true c1
      have c2 : ep ≤ 8*dep := Nat.ble_eq.mp c2
      have c3 : dep ≤ 16 := Nat.ble_eq.mp c3
      have c4 : 2^(8*dep) ≤ 256 * p + 1 := Nat.ble_eq.mp c4
      have c5 : p < 2^(8*dep) := le_of_blt c5
      have pw : (2:Nat)^(8*dep) = 256^dep := by rw [Nat.pow_mul]
      -- the common argument, for a payment row R and starting claims W0
      have main : ∀ (R W0 c t' : Nat),
          (∀ z, Hist g z → enc z = p → z.length = dep →
            VC g l j i z W0 ∧ VR g l j i z R) →
          vuses YT ST star KF ON T p dep R (fun t W => andB (Packed4.Compare.above 44 W v)
              (vnodes YT ST star KF ON T rows d N fuel (Nat.succ e) t
                (.push p (Nat.mul 8 dep) W R (.push pp ep Wp Rp s)))) c t' W0 = true →
          ∀ k, e ≤ k → k < e+(fuel+1) →
            VOb g l j i (pth ((YT4.leaf N).rd k)) (vl ((YT4.leaf N).rd k)) := by
        intro R W0 c t' start hu
        -- there is at least one word of this shape or the statement about it is empty
        have cut (z) (hz : Hist g z) (e0 : enc z % 2^(8*dep) = p) :
            Hist g (z.take dep) ∧ enc (z.take dep) = p ∧ (z.take dep).length = dep := by
          have lt (x) (hx : x ∈ z) : x < 255 := by have := hz.lt x hx; have := C.s55; omega
          have e1 : enc (z.take dep) = p := by rw [enc_take z lt dep, ← pw, e0]
          refine ⟨hz.take dep, e1, ?_⟩
          have h1 := enc_lt (z.take dep) (fun x hx => lt x (List.mem_of_mem_take hx))
          rw [e1] at h1
          have h2 : (z.take dep).length ≤ dep := by rw [List.length_take]; omega
          apply Nat.le_antisymm h2
          apply Nat.le_of_not_lt
          intro q
          have h3 : (256:Nat)^((z.take dep).length+1) ≤ 256^dep := Nat.pow_le_pow_right (by decide) q
          rw [Nat.pow_succ, ← pw] at h3
          omega
        by_cases ex : ∃ z, Hist g z ∧ enc z = p ∧ z.length = dep
        · obtain ⟨z0,hz0,ez,lz⟩ := ex
          have lt0 (x) (hx : x ∈ z0) : x < 255 := by have := hz0.lt x hx; have := C.s55; omega
          have uniq (z) (hz : Hist g z) (e0 : enc z % 2^(8*dep) = p) : z.take dep = z0 := by
            obtain ⟨u,v,w⟩ := cut z hz e0
            exact enc_inj (fun x hx => by have := u.lt x hx; have := C.s55; omega) lt0 (v.trans ez.symm)
          obtain ⟨cl,rw0⟩ := start z0 hz0 ez lz
          refine vuses_sound hj C hY hS hz0 ez lz c3 rw0 _ _ ?_ c t' W0 cl hu
          intro t2 W2 cl2 h2
          obtain ⟨ab,go⟩ := andB_iff.mp h2
          have frame : VF g l j i p (Nat.mul 8 dep) W2 R := by
            intro z hz e0
            have u := uniq z hz e0
            have pre : z0 <+: z := u ▸ List.take_prefix dep z
            exact ⟨fun a ha => ⟨(cl2 a ha).1,(cl2 a ha).2.mono pre⟩, fun a ha =>
              ⟨(rw0 a ha).1,Nat.le_trans (rw0 a ha).2 (payment_prefix g l i a pre)⟩⟩
          have rest := ih (Nat.succ e) t2 (.push _ _ _ _ (.push _ _ _ _ _)) (VS.push frame hpop) go
          intro k k1 k2
          by_cases ke : k = e
          · subst ke
            rw [hrc, hpe, hve]
            refine ⟨tall ab,?_⟩
            intro z hz e0
            have u := uniq z hz (by rw [e0, Nat.mod_eq_of_lt c5])
            have pre : z0 <+: z := u ▸ List.take_prefix dep z
            refine Site.of_act hi (fun a ha => ?_)
            have := C.s55
            exact ((cl2 a (by omega)).2.mono pre).le (Packed4.Compare.above_sound ab a j (by omega) hj)
          · exact rest k (by omega) (by omega)
        · -- no history has this word: run the program on an empty claim set
          have none (z) (hz : Hist g z) (e0 : enc z % 2^(8*dep) = p) : False := by
            obtain ⟨u,v,w⟩ := cut z hz e0
            exact ex ⟨_,u,v,w⟩
          obtain ⟨t2,W2,hh⟩ := vuses_reach _ _ _ _ hu
          obtain ⟨ab,go⟩ := andB_iff.mp hh
          have rest := ih (Nat.succ e) t2 (.push _ _ _ _ (.push _ _ _ _ _))
            (VS.push (fun z hz e0 => (none z hz e0).elim) hpop) go
          intro k k1 k2
          by_cases ke : k = e
          · subst ke
            rw [hrc, hpe, hve]
            refine ⟨tall ab,?_⟩
            intro z hz e0
            exact (none z hz (by rw [e0, Nat.mod_eq_of_lt c5])).elim
          · exact rest k (by omega) (by omega)
      have parent (z) (hz : Hist g z) (e0 : enc z = p) := hpop.1 z hz (by rw [e0]; exact c1)
      rcases Nat.mod_two_eq_zero_or_one (Nat.shiftRight hd 10) with f | f
      · change Nat.rec (motive := fun _ => Bool) _ _ (Nat.shiftRight hd 10 % 2) = true at h
        rw [f] at h
        exact main Rp Wp _ _ (fun z hz e0 _ => parent z hz e0) h
      · change Nat.rec (motive := fun _ => Bool) _ _ (Nat.shiftRight hd 10 % 2) = true at h
        rw [f] at h
        obtain ⟨d1,h⟩ := andB_iff.mp h
        have d1 : dep = 1 := Nat.eq_of_beq_eq_true d1
        refine main (rows.get (Nat.pred p)) (Packed4.Sum.blocked Wp (Nat.sub (Nat.pred p) d)) _ _ ?_ h
        intro z hz e0 lz
        obtain ⟨w1,_⟩ := parent z hz e0
        cases hz with
        | nil => simp [d1] at lz
        | cons x r hx hx' hr =>
          have : r = [] := List.length_eq_zero_iff.mp (by simp [d1] at lz; simpa using lz)
          subst this
          have px : Nat.pred p = x := by rw [← e0]; simp [enc]
          rw [px]
          refine ⟨?_, fun a ha => hrow.1 x hx a ha⟩
          intro a ha

          have h5 := C.s55
          have h6 := C.d
          have eq : ∀ r, r < 4 →
              Packed4.ln (Packed4.Sum.blocked Wp (Nat.sub x d)) (4*a+r) =
              if a < x-d then 2^47-1 else Packed4.ln Wp (4*a+r) :=
            fun r hr => Packed4.Sum.blocked_eq Wp (x-d) (by omega) a r hr ((w1 a ha).1 r hr)
          refine ⟨?_,?_⟩
          · intro r hr
            rw [eq r hr]
            have := (w1 a ha).1 r hr
            split <;> omega
          · rw [eq j hj]
            split
            next hcut =>
              apply Act.blocked
              have h7 : a ≠ g.star := by omega
              have h8 : ¬ (x ≤ g.d + a) := by omega
              simp [allowed, h7, h8]
            next => exact (w1 a ha).2


def Entry (g : Grid) (l : Links) (j i vs y : Nat) : Prop :=
  (∀ r, r < 4 → Packed4.ln vs r < 2^47) ∧ Packed4.ln vs j ≤ movement g i 43 + Packed4.ln y j

theorem initial (hj : j < 4) {YT : YT4} {vs : Nat} (hs : g.star = 43)
    (hY : AllY (VOb g l j (i+1)) YT) (y R : Nat) (h0 : pth (YT.rd y) = 0)
    (hR : VR g l j i [] R) (hv : Entry g l j i vs (vl (YT.rd y))) :
    VF g l j i 0 0 (Packed4.raise 0 43 vs) R := by
  intro z hz _
  refine ⟨?_, fun a ha => ⟨(hR a ha).1,Nat.le_trans (hR a ha).2 (payment_prefix g l i a (List.nil_prefix (l := z)))⟩⟩
  have zero : VC g l j i z 0 := by
    intro a ha
    refine ⟨fun r _ => by simp [Packed4.ln],?_⟩
    intro k xs _ _
    simp [Packed4.ln]
  refine zero.up hj (by decide) hv.1 ?_
  have q := (hY y).2
  rw [h0] at q
  have h := (act_star q).mono (List.nil_prefix (l := z))
  rw [hs] at h
  exact h.le hv.2

noncomputable def vPage (YT : YT4) (ST rows : PT) (star KF ON d vs y T N n : Nat) : Bool :=
  andB (Nat.beq (pth (YT.rd y)) 0)
  (andB (Nat.blt N (Nat.pow 2 (Nat.mul 320 n)))
    (vnodes YT ST star KF ON T rows d N n 0 0
      (.push 0 0 (Packed4.raise 0 43 vs) (rows.get 43) .nil)))

theorem vPage_sound (hj : j < 4) {YT : YT4} {ST rows : PT} {star KF ON d vs y T N n : Nat} (C : Const g star KF ON d)
    (hi : i < g.n) (hvs : Entry g l j i vs (vl (YT.rd y)))
    (hY : AllY (VOb g l j (i+1)) YT) (hS : AllR (SOb g i) ST) (hrow : VRows g l j i rows)
    (ok : vPage YT ST rows star KF ON d vs y T N n = true) : AllY (VOb g l j i) (.leaf N) := by
  obtain ⟨h1,ok⟩ := andB_iff.mp ok
  obtain ⟨h2,ok⟩ := andB_iff.mp ok
  refine AllY.leaf N n (VOb.zero g l j i 0) h2 (fun k hk => ?_)
  refine vnodes_sound hj C hi hY hS hrow n 0 0 (.push _ _ _ _ .nil) (VS.push ?_ trivial) ok k (Nat.zero_le _) (by omega)
  exact initial hj C.s55 hY y _ (Nat.eq_of_beq_eq_true h1) hrow.2 hvs

end ContactsV3.Row.Compact5.Vec
#print axioms ContactsV3.Row.Compact5.Vec.vPage_sound
