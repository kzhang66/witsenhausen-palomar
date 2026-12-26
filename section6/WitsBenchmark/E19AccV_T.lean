/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.W19FastF_T
public import WitsBenchmark.W19Seg_T
public import WitsBenchmark.W19FastV_T

@[expose] public section

/-! The packed row with the fast arithmetic of `W19FastV`, and with moment sums whose partial sums keep
a nonzero lowest limb. The kernel hashes a literal by its lowest 64 bits, so literals that are
multiples of `2^64` (digits of an unused first slot) all collide in its cache. -/
namespace W19
set_option autoImplicit false

noncomputable def Q.fc {α : Type} (q : Q) (k : Q → α) : α :=
  Q.rec (motive := fun _ => α) (fun a b c w z r => sZ a fun a => sZ b fun b => sZ c fun c => sN w fun w =>
    sN z fun z => sN r fun r => k ⟨a,b,c,w,z,r⟩) q
theorem Q.fc_eq {α : Type} (q : Q) (k : Q → α) : q.fc k = k q := by
  obtain ⟨a,b,c,w,z,r⟩ := q
  show (sZ a fun a => sZ b fun b => sZ c fun c => sN w fun w => sN z fun z => sN r fun r => k ⟨a,b,c,w,z,r⟩) = _
  simp only [sZ_eq,sN_eq]

/-! ### Coefficients `r^l/l!` -/
noncomputable def divN (x : ℤ) (d : ℕ) : ℤ :=
  Int.rec (motive := fun _ => ℤ) (fun n => Int.ofNat (Nat.div n d)) (fun n => Int.negSucc (Nat.div n d)) x
theorem divN_eq (x : ℤ) {d : ℕ} (hd : 0 < d) : divN x d = x/(d:ℤ) := by
  cases d with
  | zero => exact absurd hd (lt_irrefl _)
  | succ d => cases x <;> rfl
noncomputable def coefK {α : Type} (r0 : ℤ) (n : ℕ) : ℕ → ℤ → ℕ → (List ℤ → α) → α :=
  Nat.rec (motive := fun _ => ℕ → ℤ → ℕ → (List ℤ → α) → α) (fun _ _ _ k => k [])
    (fun _ ih l p d k => sZ (divN (mulZ p (Int.ofNat 72057594037927936)) d) fun c => sZ (mulZ p r0) fun p =>
      sN (Nat.mul (Nat.mul d 1024) (Nat.succ l)) fun d => ih (Nat.succ l) p d fun t => k (c::t)) n
theorem coefK_eq {α : Type} (r0 : ℤ) (n l : ℕ) (k : List ℤ → α) :
    coefK r0 n l (r0^l) (l.factorial*2^(10*l)) k = k ((List.range' l n).map (coefP r0)) := by
  induction n generalizing l k with
  | zero => rfl
  | succ n ih =>
    show (sZ (divN (mulZ (r0^l) (Int.ofNat 72057594037927936)) (l.factorial*2^(10*l))) fun c => sZ (mulZ (r0^l) r0) fun p =>
      sN (l.factorial*2^(10*l)*1024*(l+1)) fun d => coefK r0 n (l+1) p d fun t => k (c::t)) = _
    have h : l.factorial*2^(10*l)*1024*(l+1) = (l+1).factorial*2^(10*(l+1)) := by
      rw [Nat.factorial_succ,show 10*(l+1) = 10*l+10 by ring,pow_add]
      ring
    rw [sZ_eq,sZ_eq,sN_eq,mulZ_eq,mulZ_eq,←pow_succ,h,ih,List.range'_succ,List.map_cons,
      divN_eq _ (Nat.mul_pos (Nat.factorial_pos _) (by positivity))]
    rfl

/-! ### Moment sums -/
noncomputable def dotZ (f : Q → ℤ) (ks : List ℤ) (m : List Q) : ℤ :=
  List.rec (motive := fun _ => List Q → ℤ) (fun _ => Int.ofNat 0)
    (fun k _ ih m => List.rec (motive := fun _ => ℤ) (Int.ofNat 0) (fun q t _ => addZ (ih t) (mulZ k (f q))) m) ks m
noncomputable def dotN (f : ℤ → Q → ℕ) (ks : List ℤ) (m : List Q) : ℕ :=
  List.rec (motive := fun _ => List Q → ℕ) (fun _ => 0)
    (fun k _ ih m => List.rec (motive := fun _ => ℕ) 0 (fun q t _ => Nat.add (ih t) (f k q)) m) ks m
theorem dotZ_cons (f : Q → ℤ) (k : ℤ) (ks : List ℤ) (q : Q) (m : List Q) :
    dotZ f (k::ks) (q::m) = dotZ f ks m+k*f q := by
  show addZ (dotZ f ks m) (mulZ k (f q)) = _
  rw [addZ_eq,mulZ_eq]
theorem dotN_cons (f : ℤ → Q → ℕ) (k : ℤ) (ks : List ℤ) (q : Q) (m : List Q) :
    dotN f (k::ks) (q::m) = dotN f ks m+f k q := rfl
theorem dotZ_nil (f : Q → ℤ) (ks : List ℤ) : dotZ f ks [] = 0 := by cases ks <;> rfl
theorem dotN_nil (f : ℤ → Q → ℕ) (ks : List ℤ) : dotN f ks [] = 0 := by cases ks <;> rfl
theorem dotZ_mix (f g : Q → ℤ) (ks : List ℤ) (m : List Q) :
    dotZ (fun q => addZ (f q) (g q)) ks m = dotZ f ks m+dotZ g ks m := by
  induction ks generalizing m with
  | nil => rfl
  | cons k ks ih =>
    cases m with
    | nil => rfl
    | cons q m =>
      rw [dotZ_cons,dotZ_cons,dotZ_cons,ih,addZ_eq]
      ring
noncomputable def dotK (ks : List ℤ) (m : List Q) : Q :=
  sZ (dotZ Q.a ks m) fun a =>
  ⟨a,FR.sub (dotZ (fun q => addZ q.b q.a) ks m) a,FR.sub (dotZ (fun q => addZ q.c q.a) ks m) a,
    dotN (fun k q => Nat.mul (absN k) q.w) ks m,dotN (fun k q => Nat.mul (absN k) q.z) ks m,
    dotN (fun k q => Nat.add (Nat.mul (absN k) q.r) q.magL) ks m⟩
theorem dotK_eq (r0 : ℤ) (l n : ℕ) (m : List Q) (h : m.length ≤ n) :
    dotK ((List.range' l n).map (coefP r0)) m = dotP r0 l m := by
  unfold dotK
  rw [sZ_eq,FR.sub_eq,FR.sub_eq,dotZ_mix,dotZ_mix,add_sub_cancel_right,add_sub_cancel_right]
  induction m generalizing l n with
  | nil => simp only [dotZ_nil,dotN_nil]; rfl
  | cons q m ih =>
    cases n with
    | zero => exact absurd h (by simp)
    | succ n =>
      rw [List.range'_succ,List.map_cons,dotP,←ih (l+1) n (Nat.le_of_succ_le_succ h)]
      simp only [dotZ_cons,dotN_cons,Q.add,Q.pad,Q.times,absN_eq,Q.magL_eq,Nat.mul_eq,Nat.add_eq,Q.mk.injEq]
      refine ⟨add_comm _ _,add_comm _ _,add_comm _ _,add_comm _ _,add_comm _ _,add_comm _ _⟩

noncomputable def momV (S : Shape) (MS : ℕ) (C : Cell) (R : Q) : Q × Q × Q :=
  sZ (FR.shr (FR.add R.a 140737488355328) 48) fun r0 =>
  (FR.quarter S ⟨FR.sub R.a (FR.mul r0 281474976710656),R.b,R.c,R.w,R.z,R.r⟩).fc fun e =>
  coefK r0 (MS+1) 0 1 1 fun ks =>
  (downL S 56 (dotK ks (C.mu.take (MS+1)))).fc fun s0 =>
  (downL S 56 (dotK ks ((C.mu.drop 1).take (MS+1)))).fc fun s1 =>
  (downL S 56 (dotK ks ((C.mu.drop 2).take (MS+1)))).fc fun s2 =>
  (downL S 56 (dotK ks ((C.mu.drop 3).take (MS+1)))).fc fun s3 =>
  (downL S 56 (dotK ks ((C.mu.drop 4).take (MS+1)))).fc fun s4 =>
  sN (Nat.succ (Nat.div (Nat.mul (absN r0) C.b) 256)) fun rb =>
  sN (Nat.succ (Nat.div (Nat.mul (Nat.mul 4 e.magL) C.b) 72057594037927936)) fun q =>
  sN (Nat.succ (Nat.div (Nat.mul (FR.expU rb) (FR.expU q)) 18446744073709551616)) fun E =>
  sN (Nat.succ (Nat.div (Nat.mul (Nat.add (Nat.mul 2 (FR.tailN (MS+1) rb E)) (FR.tailN 3 q E)) C.w0)
    72057594037927936)) fun t =>
  sN (Nat.succ (Nat.div (Nat.mul t C.b) 72057594037927936)) fun t1 =>
  sN (Nat.succ (Nat.div (Nat.mul t1 C.b) 72057594037927936)) fun t2 =>
  let f := fun x y z => FR.qadd x (FR.qmul S e (FR.qadd y (FR.half S (FR.qmul S e z))))
  (FR.pad (f s0 s1 s2) t,FR.pad (FR.scale S 1 2 (f s1 s2 s3)) t1,FR.pad (FR.scale S 1 4 (f s2 s3 s4)) t2)
theorem momV_eq (S : Shape) (MS : ℕ) (C : Cell) (R : Q) : momV S MS C R = moments S MS C R := by
  rw [←FR.moments_eq]
  have h : ∀ {α : Type} (r0 : ℤ) (k : List ℤ → α), coefK r0 (MS+1) 0 1 1 k =
      k ((List.range' 0 (MS+1)).map (coefP r0)) := fun r0 k => (by simpa using coefK_eq r0 (MS+1) 0 k)
  have ht : ∀ l : List Q, (l.take (MS+1)).length ≤ MS+1 := fun l => List.length_take_le _ _
  unfold momV FR.moments
  simp only [sZ_eq,Q.fc_eq,h,dotK_eq _ _ _ _ (ht _),sN_eq,downL_eq,FR.dotP_eq,FR.down_eq,absN_eq,FR.abs_eq,
    Q.magL_eq,FR.mag_eq]

/-! ### The row -/
section row
variable (P : Panel)
noncomputable def srcV (T Y : Q) (i : ℕ) : Src :=
  let C := cellAt P i
  (FR.centred P.S Y C.U).fc fun R =>
  let m := momV P.S P.MS C R
  (FR.gauss P.S R C.tau T).fc fun G => m.1.fc fun p0 => m.2.1.fc fun p1 => m.2.2.fc fun p2 => ⟨i,R,G,p0,p1,p2⟩
theorem srcV_eq (T Y : Q) (i : ℕ) : srcV P T Y i = srcAt P T Y i := by
  unfold srcV srcAt
  simp only [Q.fc_eq,FR.centred_eq,FR.gauss_eq,momV_eq]
noncomputable def seriesV (S : Shape) (R p0 p1 : Q) : ℕ → ℕ → Q → Q → Q → List Q
  | 0,_,_,_,_ => []
  | n+1,m,w2,w1,w =>
    (FR.tidy S (FR.qsub (FR.qadd (FR.qmul S w p0) (FR.qmul S w1 p1)) (FR.scale S 1 4 w2))).fc fun L =>
    (FR.near S (FR.div 4611686018427387904 (Int.ofNat (Nat.succ m))) 62 (FR.qmul S w R)).fc fun w' =>
      L :: seriesV S R p0 p1 n (m+1) w1 w w'
theorem seriesV_eq (S : Shape) (R p0 p1 : Q) (n m : ℕ) (w2 w1 w : Q) :
    seriesV S R p0 p1 n m w2 w1 w = series S R p0 p1 n m w2 w1 w := by
  rw [←FR.series_eq]
  induction n generalizing m w2 w1 w with
  | zero => rfl
  | succ n ih => rw [seriesV,Q.fc_eq,Q.fc_eq,ih,FR.series]
noncomputable def siteV' (win : ℕ) (Y hw : Q) (i : ℕ) : List Q × ℕ :=
  let C := cellAt P i
  (FR.centred P.S Y C.U).fc fun R => (FR.offQ P win hw C.U).fc fun e =>
  (FR.near P.S unitN 62 (FR.gexp P.S (FR.sq P.S R))).fc fun G =>
  (FR.qadd (FR.qmul P.S e R) unitQ).fc fun p0 => (FR.qsub R e).fc fun p1 =>
  (FR.quarter P.S R).fc fun R4 => (FR.quarter P.S p1).fc fun p4 =>
  (seriesV P.S R4 p0 p4 (P.MT+1) 0 zeroQ zeroQ G,FR.siteTail P.MT C.bz R p0 p1 G)
theorem siteV'_eq (win : ℕ) (Y hw : Q) (i : ℕ) : siteV' P win Y hw i = siteQ P win Y hw i := by
  unfold siteV' siteQ
  simp only [Q.fc_eq,seriesV_eq,FR.siteTail_eq,FR.centred_eq,FR.offQ_eq,FR.near_eq,FR.gexp_eq,FR.sq_eq,
    FR.qadd_eq,FR.qmul_eq,FR.qsub_eq,FR.quarter_eq]

end row

end W19

