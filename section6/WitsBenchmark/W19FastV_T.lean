/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.W19FastX
public import WitsBenchmark.W19Good

@[expose] public section

/-! Fast forms of the row evaluation: the same algorithm as `rowEval`, with the integer and natural
operations written as recursors and kernel primitives. Each fast form equals the plain one. -/
namespace W19
namespace FR
set_option autoImplicit false

theorem oneN : ONE = 72057594037927936 := rfl
noncomputable def zero : Q := ⟨Int.ofNat 0,Int.ofNat 0,Int.ofNat 0,0,0,0⟩
theorem zero_eq : zero = zeroQ := rfl
theorem unit_eq : one = unitQ := rfl

noncomputable def zpow (x : ℤ) (n : ℕ) : ℤ := Nat.rec (motive := fun _ => ℤ) (Int.ofNat 1) (fun _ acc => mul acc x) n
theorem zpow_eq (x : ℤ) (n : ℕ) : zpow x n = x^n := by
  induction n with
  | zero => rw [pow_zero];rfl
  | succ n ih =>
    show mul (zpow x n) x = _
    rw [mul_eq,ih,pow_succ]

noncomputable def coefP (r0 : ℤ) (l : ℕ) : ℤ :=
  div (mul (zpow r0 l) 72057594037927936) (Int.ofNat (Nat.mul (Nat.factorial l) (Nat.pow 2 (Nat.mul 10 l))))
theorem coefP_eq (r0 : ℤ) (l : ℕ) : coefP r0 l = W19.coefP r0 l := by
  simp only [coefP,W19.coefP,div_eq,mul_eq,zpow_eq,oneN,nmul,npow]
  rfl

noncomputable def dotP (r0 : ℤ) (l : ℕ) (m : List Q) : Q :=
  List.rec (motive := fun _ => ℕ → Q) (fun _ => zero)
    (fun P _ ih l => qadd (pad (times (coefP r0 l) P) (mag P)) (ih (Nat.succ l))) m l
theorem dotP_eq (r0 : ℤ) (l : ℕ) (m : List Q) : dotP r0 l m = W19.dotP r0 l m := by
  induction m generalizing l with
  | nil => rfl
  | cons P m ih =>
    show qadd (pad (times (coefP r0 l) P) (mag P)) (dotP r0 (l+1) m) = _
    rw [ih,qadd_eq,pad_eq,times_eq,coefP_eq,mag_eq]
    rfl

noncomputable def expU (a : ℕ) : ℕ :=
  bif Nat.ble a 4611686018427387904 then (expI (Int.ofNat a)).hi
  else Nat.pow 2 (Nat.add (Nat.mul 2 (Nat.succ (Nat.div a 72057594037927936))) 60)
theorem expU_eq (a : ℕ) : expU a = W19.expU a := by
  simp only [expU,W19.expU,expI_eq,oneN,nadd,nmul,npow,nsucc,ndiv]
  rfl
noncomputable def tailN (n y E : ℕ) : ℕ :=
  Nat.succ (Nat.div (Nat.mul (Nat.pow y n) E) (Nat.mul (Nat.factorial n) (Nat.pow 2 (Nat.mul 56 n))))
theorem tailN_eq (n y E : ℕ) : tailN n y E = W19.tailN n y E := rfl

section S
variable (S : Shape)
noncomputable def moments (MS : ℕ) (C : Cell) (R : Q) : Q × Q × Q :=
  let r0 := shr (add R.a 140737488355328) 48
  let e := quarter S ⟨sub R.a (mul r0 281474976710656),R.b,R.c,R.w,R.z,R.r⟩
  let s0 := down S 56 (dotP r0 0 (C.mu.take (MS+1)))
  let s1 := down S 56 (dotP r0 0 ((C.mu.drop 1).take (MS+1)))
  let s2 := down S 56 (dotP r0 0 ((C.mu.drop 2).take (MS+1)))
  let s3 := down S 56 (dotP r0 0 ((C.mu.drop 3).take (MS+1)))
  let s4 := down S 56 (dotP r0 0 ((C.mu.drop 4).take (MS+1)))
  let rb := Nat.succ (Nat.div (Nat.mul (abs r0) C.b) 256)
  let q := Nat.succ (Nat.div (Nat.mul (Nat.mul 4 (mag e)) C.b) 72057594037927936)
  let E := Nat.succ (Nat.div (Nat.mul (expU rb) (expU q)) 18446744073709551616)
  let t := Nat.succ (Nat.div (Nat.mul (Nat.add (Nat.mul 2 (tailN (MS+1) rb E)) (tailN 3 q E)) C.w0)
    72057594037927936)
  let t1 := Nat.succ (Nat.div (Nat.mul t C.b) 72057594037927936)
  let t2 := Nat.succ (Nat.div (Nat.mul t1 C.b) 72057594037927936)
  let f := fun x y z => qadd x (qmul S e (qadd y (half S (qmul S e z))))
  (pad (f s0 s1 s2) t,pad (scale S 1 2 (f s1 s2 s3)) t1,pad (scale S 1 4 (f s2 s3 s4)) t2)
theorem moments_eq (MS : ℕ) (C : Cell) (R : Q) : moments S MS C R = W19.moments S MS C R := by
  simp only [moments,W19.moments,shr_eq,add_eq,sub_eq,mul_eq,quarter_eq,dotP_eq,down_eq,abs_eq,mag_eq,
    expU_eq,tailN_eq,qadd_eq,qmul_eq,half_eq,pad_eq,scale_eq,oneN,nadd,nmul,ndiv,nsucc]
  rfl

noncomputable def centred (Y U : Q) : Q := tidy S (qsub Y U)
theorem centred_eq (Y U : Q) : centred S Y U = W19.centred S Y U := by
  rw [centred,qsub_eq,tidy_eq]; rfl
noncomputable def tiltT (Rw tau p0 : Q) : Q :=
  tidy S (straight (qadd (qadd (sq S Rw) tau) (scale S (div 5192296858534827628530496329220096 p0.a) 56
    (straight (vary p0)))))
theorem tiltT_eq (Rw tau p0 : Q) : tiltT S Rw tau p0 = W19.tiltT S Rw tau p0 := by
  simp only [tiltT,W19.tiltT,tidy_eq,straight_eq,qadd_eq,sq_eq,scale_eq,div_eq,vary_eq,oneN]
  rfl
noncomputable def gauss (R tau T : Q) : Q := gexp S (qsub (qadd (sq S R) tau) T)
theorem gauss_eq (R tau T : Q) : gauss S R tau T = W19.gauss S R tau T := by
  simp only [gauss,W19.gauss,gexp_eq,qsub_eq,qadd_eq,sq_eq]
end S

noncomputable def gapN (Y U : Q) (b : ℕ) : ℕ := Nat.sub (abs (sub Y.a U.a)) (Nat.add (Nat.add (dev Y) (dev U)) b)
theorem gapN_eq (Y U : Q) (b : ℕ) : gapN Y U b = W19.gapN Y U b := by
  simp only [gapN,W19.gapN,abs_eq,sub_eq,dev_eq,nadd,nsub]

section P
variable (P : Panel)
noncomputable def speeds (d : List (ℕ × Q)) (jump : List (ℕ × Q)) (i : ℕ) : List Q :=
  (List.range P.U).map fun c =>
    let o := jump.foldl (fun (A : Q) (e : ℕ × Q) => bif Nat.beq e.1 c then qadd A (times 1152921504606846976 e.2) else A) zero
    let o := d.foldl (fun (A : Q) (e : ℕ × Q) =>
      pad (qadd A (times (((P.diff.getD i []).getD e.1 []).getD c 0) e.2)) (mag e.2)) o
    pad (down P.S 60 o) 16
theorem speeds_eq (d : List (ℕ × Q)) (jump : List (ℕ × Q)) (i : ℕ) : speeds P d jump i = W19.speeds P d jump i := by
  simp only [speeds,W19.speeds,qadd_eq,times_eq,pad_eq,mag_eq,down_eq,zero_eq]
  rfl

noncomputable def series (S : Shape) (R p0 p1 : Q) : ℕ → ℕ → Q → Q → Q → List Q
  | 0,_,_,_,_ => []
  | n+1,m,w2,w1,w =>
    tidy S (qsub (qadd (qmul S w p0) (qmul S w1 p1)) (scale S 1 4 w2)) ::
      series S R p0 p1 n (m+1) w1 w (near S (div 4611686018427387904 (Int.ofNat (Nat.succ m))) 62 (qmul S w R))
theorem series_eq (S : Shape) (R p0 p1 : Q) (n m : ℕ) (w2 w1 w : Q) :
    series S R p0 p1 n m w2 w1 w = W19.series S R p0 p1 n m w2 w1 w := by
  induction n generalizing m w2 w1 w with
  | zero => rfl
  | succ n ih =>
    rw [series,W19.series,Q.force_eq,Q.force_eq,ih]
    simp only [tidy_eq,qsub_eq,qadd_eq,qmul_eq,scale_eq,near_eq,div_eq,iofn,nsucc]
    push_cast
    rfl

noncomputable def siteTail (MT b : ℕ) (R p0 p1 G : Q) : ℕ :=
  let rb := Nat.succ (Nat.div (Nat.mul (mag R) b) 72057594037927936)
  let E := Nat.succ (Nat.div (expU rb) 16)
  let t := Nat.add (Nat.add (Nat.add (Nat.div (Nat.mul (tailN (MT+1) rb E) (mag p0)) 72057594037927936)
    (Nat.div (Nat.mul (tailN MT rb E) (Nat.succ (Nat.div (Nat.mul (mag p1) b) 72057594037927936))) 72057594037927936))
    (Nat.div (Nat.mul (tailN (MT-1) rb E) (Nat.succ (Nat.div (Nat.mul b b) 72057594037927936))) 72057594037927936)) 3
  Nat.succ (Nat.div (Nat.mul t (mag G)) 72057594037927936)
theorem siteTail_eq (MT b : ℕ) (R p0 p1 G : Q) : siteTail MT b R p0 p1 G = W19.siteTail MT b R p0 p1 G := by
  simp only [siteTail,W19.siteTail,mag_eq,expU_eq,tailN_eq,oneN,nadd,nmul,ndiv,nsucc]

noncomputable def srcAt (T Y : Q) (i : ℕ) : Src :=
  let C := cellAt P i
  let R := centred P.S Y C.U
  let m := moments P.S P.MS C R
  ⟨i,R,gauss P.S R C.tau T,m.1,m.2.1,m.2.2⟩
theorem srcAt_eq (T Y : Q) (i : ℕ) : srcAt P T Y i = W19.srcAt P T Y i := by
  simp only [srcAt,W19.srcAt,centred_eq,moments_eq,gauss_eq]
noncomputable def numQ (win : ℕ) (s : Src) : Q :=
  qmul P.S s.G (bif Nat.beq s.i win then qneg s.p1 else
    qsub (qmul P.S (qsub (cellAt P win).U (cellAt P s.i).U) s.p0) s.p1)
theorem numQ_eq (win : ℕ) (s : Src) : numQ P win s = W19.numQ P win s := by
  simp only [numQ,W19.numQ,qmul_eq,qneg_eq,qsub_eq]
noncomputable def denQ (s : Src) : Q := qmul P.S s.G s.p0
theorem denQ_eq (s : Src) : denQ P s = W19.denQ P s := qmul_eq _ _ _
noncomputable def offQ (win : ℕ) (hw u : Q) : Q := tidy P.S (qadd hw (qsub u (cellAt P win).U))
theorem offQ_eq (win : ℕ) (hw u : Q) : offQ P win hw u = W19.offQ P win hw u := by
  simp only [offQ,W19.offQ,tidy_eq,qadd_eq,qsub_eq]
noncomputable def colQ (win : ℕ) (hw V : Q) (s : Src) : Q :=
  qmul P.S (qmul P.S s.G (qadd (qadd s.p0 (qmul P.S (offQ P win hw (cellAt P s.i).U)
    (qsub (qmul P.S s.R s.p0) s.p1))) (qsub (qmul P.S s.R s.p1) s.p2))) V
theorem colQ_eq (win : ℕ) (hw V : Q) (s : Src) : colQ P win hw V s = W19.colQ P win hw V s := by
  simp only [colQ,W19.colQ,qmul_eq,qadd_eq,qsub_eq,offQ_eq]
noncomputable def jumpQ (win : ℕ) (T Y hw V : Q) (f : ℕ) (e : Bool) : Q :=
  near P.S (bif e then neg fifthQ else fifthQ) 62
    (qmul P.S (qmul P.S (gauss P.S (centred P.S Y (knotAt P f e).u) (knotAt P f e).L T)
      (offQ P win hw (knotAt P f e).u)) V)
theorem jumpQ_eq (win : ℕ) (T Y hw V : Q) (f : ℕ) (e : Bool) :
    jumpQ P win T Y hw V f e = W19.jumpQ P win T Y hw V f e := by
  simp only [jumpQ,W19.jumpQ,near_eq,neg_eq,qmul_eq,gauss_eq,centred_eq,offQ_eq]
noncomputable def siteQ (win : ℕ) (Y hw : Q) (i : ℕ) : List Q × ℕ :=
  let C := cellAt P i
  let R := centred P.S Y C.U
  let e := offQ P win hw C.U
  let G := near P.S unitN 62 (gexp P.S (sq P.S R))
  let p0 := qadd (qmul P.S e R) one
  let p1 := qsub R e
  (series P.S (quarter P.S R) p0 (quarter P.S p1) (P.MT+1) 0 zero zero G,siteTail P.MT C.bz R p0 p1 G)
theorem siteQ_eq (win : ℕ) (Y hw : Q) (i : ℕ) : siteQ P win Y hw i = W19.siteQ P win Y hw i := by
  simp only [siteQ,W19.siteQ,series_eq,siteTail_eq,centred_eq,offQ_eq,near_eq,gexp_eq,sq_eq,qadd_eq,
    qmul_eq,qsub_eq,quarter_eq,unit_eq,zero_eq]
noncomputable def priceQ (win : ℕ) (Y hw : Q) (f : ℕ) (e : Bool) : Q :=
  qmul P.S (near P.S unitN 62 (gexp P.S (sq P.S (centred P.S Y (knotAt P f e).u)))) (offQ P win hw (knotAt P f e).u)
theorem priceQ_eq (win : ℕ) (Y hw : Q) (f : ℕ) (e : Bool) : priceQ P win Y hw f e = W19.priceQ P win Y hw f e := by
  simp only [priceQ,W19.priceQ,qmul_eq,near_eq,gexp_eq,sq_eq,centred_eq,offQ_eq]
noncomputable def gradQ (win : ℕ) (Y J hw : Q) (f : ℕ) (e : Bool) (q : Q) : Q :=
  qmul P.S (qmul P.S q (qadd (half P.S (qmul P.S (offQ P win hw (knotAt P f e).u) (centred P.S Y (knotAt P f e).u)))
    one)) J
theorem gradQ_eq (win : ℕ) (Y J hw : Q) (f : ℕ) (e : Bool) (q : Q) :
    gradQ P win Y J hw f e q = W19.gradQ P win Y J hw f e q := by
  simp only [gradQ,W19.gradQ,qmul_eq,qadd_eq,half_eq,offQ_eq,centred_eq,unit_eq]

noncomputable def farOK (g : Seg) (Y J T hw V : Q) (s : ℕ) : Bool :=
  let v := Nat.mul (Nat.succ (Nat.div (mag V) 72057594037927936)) 4
  let t₁ := mul (sub (add (Int.ofNat (lnTwo (Nat.mul 50000 v))) (mul 2 (Int.ofNat (dev T)))) (mul 2 T.a)) 72057594037927936
  let t₂ := Nat.mul (lnTwo (Nat.mul 50000 s)) 72057594037927936
  Nat.ble (mag Y) 4323455642275676160 && Nat.ble (mag J) 144115188075855872 && Nat.ble (mag hw) 1441151880758558720 &&
    ((List.range P.cells.length).all fun i =>
      (g.near.contains i || le (add t₁ (mul (mul 2 (cellAt P i).lx) 72057594037927936))
        (Int.ofNat (Nat.mul (gapN Y (cellAt P i).U (cellAt P i).b) (gapN Y (cellAt P i).U (cellAt P i).b)))) &&
      (g.site.contains i || Nat.ble t₂ (Nat.mul (gapN Y (cellAt P i).U (cellAt P i).bz) (gapN Y (cellAt P i).U (cellAt P i).bz)))) &&
    ((List.range P.U).all fun c => [false,true].all fun e =>
      (g.src.contains (c,e) || le (add t₁ (mul (mul 2 (knotAt P (cutAt P c) e).lx) 72057594037927936))
        (Int.ofNat (Nat.mul (gapN Y (knotAt P (cutAt P c) e).u 0) (gapN Y (knotAt P (cutAt P c) e).u 0)))) &&
        (g.obs.contains (cutAt P c,e) || Nat.ble t₂ (Nat.mul (gapN Y (knotAt P (cutAt P c) e).u 0) (gapN Y (knotAt P (cutAt P c) e).u 0))))
theorem farOK_eq (g : Seg) (Y J T hw V : Q) (s : ℕ) : farOK P g Y J T hw V s = W19.farOK P g Y J T hw V s := by
  simp only [farOK,W19.farOK,mag_eq,dev_eq,le_eq,add_eq,mul_eq,sub_eq,gapN_eq,iofn,oneN,nmul,ndiv,nsucc]
  push_cast
  rfl

noncomputable def rowTail (g : Seg) (Y J T hw V : Q) (src : List Src) : RowOut :=
  let d : List (ℕ × Q) := src.map fun s => (s.i,colQ P g.win hw V s)
  let jump : List (ℕ × Q) := g.src.map fun s => (s.1,jumpQ P g.win T Y hw V (cutAt P s.1) s.2)
  let both := g.site.map fun i => siteQ P g.win Y hw i
  let s := Nat.add (Nat.div (Nat.add (Nat.mul (d.foldl (fun n e => Nat.add n (mag e.2)) 0) 4)
    (jump.foldl (fun n e => Nat.add n (mag e.2)) 0)) 72057594037927936) 2
  ⟨both.map Prod.fst,g.site.map fun i => speeds P d jump i,both.map Prod.snd,
    g.obs.map fun s =>
      let q := priceQ P g.win Y hw s.1 s.2
      (q,speeds P d jump (endAt s.1 s.2),gradQ P g.win Y J hw s.1 s.2 q),
    farOK P g Y J T hw V s⟩
theorem rowTail_eq (g : Seg) (Y J T hw V : Q) (src : List Src) :
    rowTail P g Y J T hw V src = W19.rowTail P g Y J T hw V src := by
  simp only [rowTail,W19.rowTail,colQ_eq,jumpQ_eq,siteQ_eq,speeds_eq,priceQ_eq,gradQ_eq,farOK_eq,mag_eq,
    oneN,nadd,nmul,ndiv]

noncomputable def rowCore (g : Seg) (Y J T : Q) (src : List Src) : RowOut :=
  let num := src.foldl (fun (A : Q) (s : Src) => qadd A (numQ P g.win s)) ⟨0,0,0,0,0,16⟩
  let den := tidy P.S (src.foldl (fun (A : Q) (s : Src) => qadd A (denQ P s)) ⟨0,0,0,0,0,16⟩)
  let iv := inv P.S den
  let o := rowTail P g Y J T (qmul P.S num iv) (qmul P.S J iv) src
  bif invOK P.S den then o else ⟨o.site,o.speed,o.rem,o.ends,false⟩
theorem rowCore_eq (g : Seg) (Y J T : Q) (src : List Src) : rowCore P g Y J T src = W19.rowCore P g Y J T src := by
  simp only [rowCore,W19.rowCore,qadd_eq,numQ_eq,denQ_eq,tidy_eq,inv_eq,qmul_eq,rowTail_eq,invOK_eq,Q.force_eq,
    rowTailF_eq]
  split <;> rename_i h <;> (try rw [h]) <;> rfl

noncomputable def shiftRow (j : ℤ) : Q × Q :=
  let x := div (mul j 72057594037927936) (Int.ofNat P.H)
  let r := P.steps.foldl (fun (A : Q × Q) (s : ℤ × Q) =>
    let g := sig (sub (mul 2 x) s.1)
    let m := mag s.2
    let d := shr (mul (mul 2 g.1) (sub 72057594037927936 g.1)) 56
    (pad (qadd A.1 (times g.1 s.2)) (Nat.mul g.2 m),pad (qadd A.2 (times d s.2)) (Nat.mul (Nat.add (Nat.mul 2 g.2) 2) m)))
    (times 72057594037927936 P.base,⟨Int.ofNat 5192296858534827628530496329220096,Int.ofNat 0,Int.ofNat 0,0,0,0⟩)
  (qadd (down P.S 56 r.1) ⟨x,Int.ofNat 0,Int.ofNat 0,0,0,1⟩,down P.S 56 r.2)
theorem shiftRow_eq (j : ℤ) : shiftRow P j = W19.shiftRow P j := by
  simp only [shiftRow,W19.shiftRow,div_eq,mul_eq,sig_eq,sub_eq,mag_eq,shr_eq,pad_eq,qadd_eq,times_eq,down_eq,
    iofn,oneN,nmul,nadd]
  rfl

noncomputable def rowEval (g : Seg) (j : ℤ) : RowOut :=
  let Y := (shiftRow P j).1
  let W := cellAt P g.win
  let Rw := centred P.S Y W.U
  let pw := moments P.S P.MS W Rw
  let T := tiltT P.S Rw W.tau pw.1
  rowCore P g Y (shiftRow P j).2 T (g.near.map fun i =>
    bif Nat.beq i g.win then ⟨i,Rw,gauss P.S Rw W.tau T,pw.1,pw.2.1,pw.2.2⟩ else srcAt P T Y i)
theorem rowEval_eq (g : Seg) (j : ℤ) : rowEval P g j = W19.rowEval P g j := by
  rw [W19.rowEval_eq]
  simp only [rowEval,shiftRow_eq,centred_eq,moments_eq,tiltT_eq,gauss_eq,srcAt_eq,rowCore_eq]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  cases hb : Nat.beq i g.win
  · rfl
  · have he : i = g.win := Nat.eq_of_beq_eq_true hb
    subst he
    rfl
end P
end FR
end W19

namespace W19
end W19

