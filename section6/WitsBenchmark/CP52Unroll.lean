/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP52Guard_T

@[expose] public section

namespace Wits.Gaussian.V14.Phase.Window
set_option maxRecDepth 60000
set_option maxHeartbeats 60000000
set_option Elab.async false
set_option autoImplicit false

def unroll0 : Engine := fun r c a0 b0 =>
  let a1 := Nat.shiftRight (Nat.mul a0 b0) 430
  let b1 := Nat.shiftRight (Nat.mul b0 c) 430
  let a2 := Nat.shiftRight (Nat.mul a1 b1) 430
  let b2 := Nat.shiftRight (Nat.mul b1 c) 430
  let a3 := Nat.shiftRight (Nat.mul a2 b2) 430
  let b3 := Nat.shiftRight (Nat.mul b2 c) 430
  let a4 := Nat.shiftRight (Nat.mul a3 b3) 430
  let b4 := Nat.shiftRight (Nat.mul b3 c) 430
  let a5 := Nat.shiftRight (Nat.mul a4 b4) 430
  let b5 := Nat.shiftRight (Nat.mul b4 c) 430
  let a6 := Nat.shiftRight (Nat.mul a5 b5) 430
  let b6 := Nat.shiftRight (Nat.mul b5 c) 430
  let a7 := Nat.shiftRight (Nat.mul a6 b6) 430
  let b7 := Nat.shiftRight (Nat.mul b6 c) 430
  let a8 := Nat.shiftRight (Nat.mul a7 b7) 430
  let b8 := Nat.shiftRight (Nat.mul b7 c) 430
  let a9 := Nat.shiftRight (Nat.mul a8 b8) 430
  let b9 := Nat.shiftRight (Nat.mul b8 c) 430
  let a10 := Nat.shiftRight (Nat.mul a9 b9) 430
  let b10 := Nat.shiftRight (Nat.mul b9 c) 430
  let a11 := Nat.shiftRight (Nat.mul a10 b10) 430
  let b11 := Nat.shiftRight (Nat.mul b10 c) 430
  let a12 := Nat.shiftRight (Nat.mul a11 b11) 430
  let b12 := Nat.shiftRight (Nat.mul b11 c) 430
  let a13 := Nat.shiftRight (Nat.mul a12 b12) 430
  let b13 := Nat.shiftRight (Nat.mul b12 c) 430
  let a14 := Nat.shiftRight (Nat.mul a13 b13) 430
  let b14 := Nat.shiftRight (Nat.mul b13 c) 430
  let a15 := Nat.shiftRight (Nat.mul a14 b14) 430
  let b15 := Nat.shiftRight (Nat.mul b14 c) 430
  let a16 := Nat.shiftRight (Nat.mul a15 b15) 430
  let b16 := Nat.shiftRight (Nat.mul b15 c) 430
  let a17 := Nat.shiftRight (Nat.mul a16 b16) 430
  let b17 := Nat.shiftRight (Nat.mul b16 c) 430
  let a18 := Nat.shiftRight (Nat.mul a17 b17) 430
  let b18 := Nat.shiftRight (Nat.mul b17 c) 430
  let a19 := Nat.shiftRight (Nat.mul a18 b18) 430
  let b19 := Nat.shiftRight (Nat.mul b18 c) 430
  let a20 := Nat.shiftRight (Nat.mul a19 b19) 430
  let b20 := Nat.shiftRight (Nat.mul b19 c) 430
  let a21 := Nat.shiftRight (Nat.mul a20 b20) 430
  let b21 := Nat.shiftRight (Nat.mul b20 c) 430
  let a22 := Nat.shiftRight (Nat.mul a21 b21) 430
  let b22 := Nat.shiftRight (Nat.mul b21 c) 430
  let a23 := Nat.shiftRight (Nat.mul a22 b22) 430
  let b23 := Nat.shiftRight (Nat.mul b22 c) 430
  let a24 := Nat.shiftRight (Nat.mul a23 b23) 430
  let b24 := Nat.shiftRight (Nat.mul b23 c) 430
  let a25 := Nat.shiftRight (Nat.mul a24 b24) 430
  let b25 := Nat.shiftRight (Nat.mul b24 c) 430
  let a26 := Nat.shiftRight (Nat.mul a25 b25) 430
  let b26 := Nat.shiftRight (Nat.mul b25 c) 430
  let a27 := Nat.shiftRight (Nat.mul a26 b26) 430
  let b27 := Nat.shiftRight (Nat.mul b26 c) 430
  (a27,b27,(appendWord r 1 26 a0 (appendWord r 1 25 a1 (appendWord r 1 24 a2 (appendWord r 1 23 a3 (appendWord r 1 22 a4 (appendWord r 1 21 a5 (appendWord r 1 20 a6 (appendWord r 1 19 a7 (appendWord r 1 18 a8 (appendWord r 1 17 a9 (appendWord r 1 16 a10 (appendWord r 1 15 a11 (appendWord r 1 14 a12 (appendWord r 1 13 a13 (appendWord r 1 12 a14 (appendWord r 1 11 a15 (appendWord r 1 10 a16 (appendWord r 1 9 a17 (appendWord r 1 8 a18 (appendWord r 1 7 a19 (appendWord r 1 6 a20 (appendWord r 1 5 a21 (appendWord r 1 4 a22 (appendWord r 1 3 a23 (appendWord r 1 2 a24 (appendWord r 1 1 a25 (appendWord r 1 0 a26 0))))))))))))))))))))))))))))

theorem unroll0_eq : unroll0 = blockTree 0 := by
  rw [blockTree]
  funext r c a0 b0
  let a1 := nextNat a0 b0
  let b1 := nextNat b0 c
  let a2 := nextNat a1 b1
  let b2 := nextNat b1 c
  let a3 := nextNat a2 b2
  let b3 := nextNat b2 c
  let a4 := nextNat a3 b3
  let b4 := nextNat b3 c
  let a5 := nextNat a4 b4
  let b5 := nextNat b4 c
  let a6 := nextNat a5 b5
  let b6 := nextNat b5 c
  let a7 := nextNat a6 b6
  let b7 := nextNat b6 c
  let a8 := nextNat a7 b7
  let b8 := nextNat b7 c
  let a9 := nextNat a8 b8
  let b9 := nextNat b8 c
  let a10 := nextNat a9 b9
  let b10 := nextNat b9 c
  let a11 := nextNat a10 b10
  let b11 := nextNat b10 c
  let a12 := nextNat a11 b11
  let b12 := nextNat b11 c
  let a13 := nextNat a12 b12
  let b13 := nextNat b12 c
  let a14 := nextNat a13 b13
  let b14 := nextNat b13 c
  let a15 := nextNat a14 b14
  let b15 := nextNat b14 c
  let a16 := nextNat a15 b15
  let b16 := nextNat b15 c
  let a17 := nextNat a16 b16
  let b17 := nextNat b16 c
  let a18 := nextNat a17 b17
  let b18 := nextNat b17 c
  let a19 := nextNat a18 b18
  let b19 := nextNat b18 c
  let a20 := nextNat a19 b19
  let b20 := nextNat b19 c
  let a21 := nextNat a20 b20
  let b21 := nextNat b20 c
  let a22 := nextNat a21 b21
  let b22 := nextNat b21 c
  let a23 := nextNat a22 b22
  let b23 := nextNat b22 c
  let a24 := nextNat a23 b23
  let b24 := nextNat b23 c
  let a25 := nextNat a24 b24
  let b25 := nextNat b24 c
  let a26 := nextNat a25 b25
  let b26 := nextNat b25 c
  let a27 := nextNat a26 b26
  let b27 := nextNat b26 c
  let v27 := (0:Nat)
  have h27 : leaf 0 r c a27 b27 = (a27,b27,v27) := rfl
  let v26 := appendWord r 1 0 a26 v27
  have h26 : leaf 1 r c a26 b26 = (a27,b27,v26) :=
    congrArg (fun t : Nat × Nat × Nat =>
      (t.1,t.2.1,appendWord r 1 0 a26 t.2.2)) h27
  let v25 := appendWord r 1 1 a25 v26
  have h25 : leaf 2 r c a25 b25 = (a27,b27,v25) :=
    congrArg (fun t : Nat × Nat × Nat =>
      (t.1,t.2.1,appendWord r 1 1 a25 t.2.2)) h26
  let v24 := appendWord r 1 2 a24 v25
  have h24 : leaf 3 r c a24 b24 = (a27,b27,v24) :=
    congrArg (fun t : Nat × Nat × Nat =>
      (t.1,t.2.1,appendWord r 1 2 a24 t.2.2)) h25
  let v23 := appendWord r 1 3 a23 v24
  have h23 : leaf 4 r c a23 b23 = (a27,b27,v23) :=
    congrArg (fun t : Nat × Nat × Nat =>
      (t.1,t.2.1,appendWord r 1 3 a23 t.2.2)) h24
  let v22 := appendWord r 1 4 a22 v23
  have h22 : leaf 5 r c a22 b22 = (a27,b27,v22) :=
    congrArg (fun t : Nat × Nat × Nat =>
      (t.1,t.2.1,appendWord r 1 4 a22 t.2.2)) h23
  let v21 := appendWord r 1 5 a21 v22
  have h21 : leaf 6 r c a21 b21 = (a27,b27,v21) :=
    congrArg (fun t : Nat × Nat × Nat =>
      (t.1,t.2.1,appendWord r 1 5 a21 t.2.2)) h22
  let v20 := appendWord r 1 6 a20 v21
  have h20 : leaf 7 r c a20 b20 = (a27,b27,v20) :=
    congrArg (fun t : Nat × Nat × Nat =>
      (t.1,t.2.1,appendWord r 1 6 a20 t.2.2)) h21
  let v19 := appendWord r 1 7 a19 v20
  have h19 : leaf 8 r c a19 b19 = (a27,b27,v19) :=
    congrArg (fun t : Nat × Nat × Nat =>
      (t.1,t.2.1,appendWord r 1 7 a19 t.2.2)) h20
  let v18 := appendWord r 1 8 a18 v19
  have h18 : leaf 9 r c a18 b18 = (a27,b27,v18) :=
    congrArg (fun t : Nat × Nat × Nat =>
      (t.1,t.2.1,appendWord r 1 8 a18 t.2.2)) h19
  let v17 := appendWord r 1 9 a17 v18
  have h17 : leaf 10 r c a17 b17 = (a27,b27,v17) :=
    congrArg (fun t : Nat × Nat × Nat =>
      (t.1,t.2.1,appendWord r 1 9 a17 t.2.2)) h18
  let v16 := appendWord r 1 10 a16 v17
  have h16 : leaf 11 r c a16 b16 = (a27,b27,v16) :=
    congrArg (fun t : Nat × Nat × Nat =>
      (t.1,t.2.1,appendWord r 1 10 a16 t.2.2)) h17
  let v15 := appendWord r 1 11 a15 v16
  have h15 : leaf 12 r c a15 b15 = (a27,b27,v15) :=
    congrArg (fun t : Nat × Nat × Nat =>
      (t.1,t.2.1,appendWord r 1 11 a15 t.2.2)) h16
  let v14 := appendWord r 1 12 a14 v15
  have h14 : leaf 13 r c a14 b14 = (a27,b27,v14) :=
    congrArg (fun t : Nat × Nat × Nat =>
      (t.1,t.2.1,appendWord r 1 12 a14 t.2.2)) h15
  let v13 := appendWord r 1 13 a13 v14
  have h13 : leaf 14 r c a13 b13 = (a27,b27,v13) :=
    congrArg (fun t : Nat × Nat × Nat =>
      (t.1,t.2.1,appendWord r 1 13 a13 t.2.2)) h14
  let v12 := appendWord r 1 14 a12 v13
  have h12 : leaf 15 r c a12 b12 = (a27,b27,v12) :=
    congrArg (fun t : Nat × Nat × Nat =>
      (t.1,t.2.1,appendWord r 1 14 a12 t.2.2)) h13
  let v11 := appendWord r 1 15 a11 v12
  have h11 : leaf 16 r c a11 b11 = (a27,b27,v11) :=
    congrArg (fun t : Nat × Nat × Nat =>
      (t.1,t.2.1,appendWord r 1 15 a11 t.2.2)) h12
  let v10 := appendWord r 1 16 a10 v11
  have h10 : leaf 17 r c a10 b10 = (a27,b27,v10) :=
    congrArg (fun t : Nat × Nat × Nat =>
      (t.1,t.2.1,appendWord r 1 16 a10 t.2.2)) h11
  let v9 := appendWord r 1 17 a9 v10
  have h9 : leaf 18 r c a9 b9 = (a27,b27,v9) :=
    congrArg (fun t : Nat × Nat × Nat =>
      (t.1,t.2.1,appendWord r 1 17 a9 t.2.2)) h10
  let v8 := appendWord r 1 18 a8 v9
  have h8 : leaf 19 r c a8 b8 = (a27,b27,v8) :=
    congrArg (fun t : Nat × Nat × Nat =>
      (t.1,t.2.1,appendWord r 1 18 a8 t.2.2)) h9
  let v7 := appendWord r 1 19 a7 v8
  have h7 : leaf 20 r c a7 b7 = (a27,b27,v7) :=
    congrArg (fun t : Nat × Nat × Nat =>
      (t.1,t.2.1,appendWord r 1 19 a7 t.2.2)) h8
  let v6 := appendWord r 1 20 a6 v7
  have h6 : leaf 21 r c a6 b6 = (a27,b27,v6) :=
    congrArg (fun t : Nat × Nat × Nat =>
      (t.1,t.2.1,appendWord r 1 20 a6 t.2.2)) h7
  let v5 := appendWord r 1 21 a5 v6
  have h5 : leaf 22 r c a5 b5 = (a27,b27,v5) :=
    congrArg (fun t : Nat × Nat × Nat =>
      (t.1,t.2.1,appendWord r 1 21 a5 t.2.2)) h6
  let v4 := appendWord r 1 22 a4 v5
  have h4 : leaf 23 r c a4 b4 = (a27,b27,v4) :=
    congrArg (fun t : Nat × Nat × Nat =>
      (t.1,t.2.1,appendWord r 1 22 a4 t.2.2)) h5
  let v3 := appendWord r 1 23 a3 v4
  have h3 : leaf 24 r c a3 b3 = (a27,b27,v3) :=
    congrArg (fun t : Nat × Nat × Nat =>
      (t.1,t.2.1,appendWord r 1 23 a3 t.2.2)) h4
  let v2 := appendWord r 1 24 a2 v3
  have h2 : leaf 25 r c a2 b2 = (a27,b27,v2) :=
    congrArg (fun t : Nat × Nat × Nat =>
      (t.1,t.2.1,appendWord r 1 24 a2 t.2.2)) h3
  let v1 := appendWord r 1 25 a1 v2
  have h1 : leaf 26 r c a1 b1 = (a27,b27,v1) :=
    congrArg (fun t : Nat × Nat × Nat =>
      (t.1,t.2.1,appendWord r 1 25 a1 t.2.2)) h2
  let v0 := appendWord r 1 26 a0 v1
  have h0 : leaf 27 r c a0 b0 = (a27,b27,v0) :=
    congrArg (fun t : Nat × Nat × Nat =>
      (t.1,t.2.1,appendWord r 1 26 a0 t.2.2)) h1
  apply Eq.trans _ h0.symm
  rfl

def unroll1 : Engine := fun r c a b =>
  let s := unroll0 r c a b
  let t := unroll0 r c s.1 s.2.1
  (t.1,t.2.1,if r then Nat.add s.2.2 (Nat.shiftLeft t.2.2 74304)
    else Nat.add (Nat.shiftLeft s.2.2 74304) t.2.2)

theorem unroll1_eq : unroll1 = blockTree 1 := by
  rw [blockTree,← unroll0_eq]
  funext r c a b
  cases r <;> rfl

def unroll2 : Engine := fun r c a b =>
  let s := unroll1 r c a b
  let t := unroll1 r c s.1 s.2.1
  (t.1,t.2.1,if r then Nat.add s.2.2 (Nat.shiftLeft t.2.2 148608)
    else Nat.add (Nat.shiftLeft s.2.2 148608) t.2.2)

theorem unroll2_eq : unroll2 = blockTree 2 := by
  rw [blockTree,← unroll1_eq]
  funext r c a b
  cases r <;> rfl

def unroll3 : Engine := fun r c a b =>
  let s := unroll2 r c a b
  let t := unroll2 r c s.1 s.2.1
  (t.1,t.2.1,if r then Nat.add s.2.2 (Nat.shiftLeft t.2.2 297216)
    else Nat.add (Nat.shiftLeft s.2.2 297216) t.2.2)

theorem unroll3_eq : unroll3 = blockTree 3 := by
  rw [blockTree,← unroll2_eq]
  funext r c a b
  cases r <;> rfl

def unroll4 : Engine := fun r c a b =>
  let s := unroll3 r c a b
  let t := unroll3 r c s.1 s.2.1
  (t.1,t.2.1,if r then Nat.add s.2.2 (Nat.shiftLeft t.2.2 594432)
    else Nat.add (Nat.shiftLeft s.2.2 594432) t.2.2)

theorem unroll4_eq : unroll4 = blockTree 4 := by
  rw [blockTree,← unroll3_eq]
  funext r c a b
  cases r <;> rfl

def unroll5 : Engine := fun r c a b =>
  let s := unroll4 r c a b
  let t := unroll4 r c s.1 s.2.1
  (t.1,t.2.1,if r then Nat.add s.2.2 (Nat.shiftLeft t.2.2 1188864)
    else Nat.add (Nat.shiftLeft s.2.2 1188864) t.2.2)

theorem unroll5_eq : unroll5 = blockTree 5 := by
  rw [blockTree,← unroll4_eq]
  funext r c a b
  cases r <;> rfl

def unroll6 : Engine := fun r c a b =>
  let s := unroll5 r c a b
  let t := unroll5 r c s.1 s.2.1
  (t.1,t.2.1,if r then Nat.add s.2.2 (Nat.shiftLeft t.2.2 2377728)
    else Nat.add (Nat.shiftLeft s.2.2 2377728) t.2.2)

theorem unroll6_eq : unroll6 = blockTree 6 := by
  rw [blockTree,← unroll5_eq]
  funext r c a b
  cases r <;> rfl

def unroll3105 : Engine :=
  composeBlock 1728 1377 unroll6
  (composeBlock 864 513 unroll5
  (composeBlock 432 81 unroll4
  (composeBlock 54 27 unroll1 unroll0)))

theorem unroll3105_eq : unroll3105 = run3105 := by
  rw [unroll3105,run3105,unroll6_eq,unroll5_eq,unroll4_eq,unroll1_eq,unroll0_eq]

def unrollRibbon (c a b d e : Nat) : Nat :=
  Nat.add (unroll3105 false c a b).2.2
    (Nat.shiftLeft (unroll3105 true c d e).2.2 8544960)

theorem unrollRibbon_eq (c a b d e : ℕ) :
    unrollRibbon c a b d e = ribbon c a b d e := by
  unfold unrollRibbon ribbon
  rw [unroll3105_eq]
  rfl

def maskWord7 (x j : Nat) := Nat.land x (Nat.sub (slide7 1 j) 1)

theorem maskWord7_eq (x j : ℕ) : maskWord7 x j = take7 x j := by
  change (x &&& (slide7 1 j - 1)) = x % slide7 1 j
  simp only [slide7_eq,one_mul,R7,← pow_mul,Nat.and_two_pow_sub_one_eq_mod]

theorem take_drop7 (x l h : ℕ) :
    maskWord7 (drop7 x l) (h+1) = drop7 (take7 x (l+h+1)) l := by
  have hd (a b : ℕ) : drop7 a b = a / R7^b := by
    change a >>> (slot*b) = _
    rw [Nat.shiftRight_eq_div_pow,pow_mul]
    rfl
  have ht (a b : ℕ) : take7 a b = a % R7^b := by
    change a % slide7 1 b = _
    rw [slide7_eq,one_mul]
  rw [maskWord7_eq,ht,hd,hd,ht,add_assoc l h 1,pow_add R7 l (h+1),Nat.mod_mul_right_div_self]

def maskedCell7 (r x j : Nat) : Nat :=
  let l := j - 6210
  let h := j - l
  let v := maskWord7 (drop7 x l) (h+1)
  let g := Nat.mul r v
  let t := drop7 g h
  if t == drop7 (g+r) h then take7 t 1 else cell7 (Nat.mul r x) j

theorem maskedCell7_eq (r x j : ℕ) :
    maskedCell7 r x j = cell7 (Nat.mul r x) j := by
  have he := take_drop7 x (j-6210) (j-(j-6210))
  rw [Nat.add_sub_of_le (Nat.sub_le _ _)] at he
  rw [← guardedCell7_eq]
  simp only [guardedCell7,maskedCell7,he]

def maskedCharge7 (p : RayRow) (r H K : Nat) : Int :=
  let j := 18204 - anchor7 p
  let y := maskedCell7 r H j
  if p.q then
    let t := maskedCell7 r K j
    let g := 2*135*(unit430:Int)^2*linear7 p.u y +
              (unit430:Int)*square7 p.u t - (8100*(unit430:Int)+p.u*135)*square7 p.u y
    (p.u-p.x)/25+g/(2*135^2*(unit430:Int)^3)
  else
    (p.u-p.x)^2/(25*(unit430:Int))+square7 p.u y/(135*(unit430:Int)^2)

theorem maskedCharge7_eq (p : RayRow) (r H K : ℕ) :
    maskedCharge7 p r H K = charge7 p r H K := by
  simp only [maskedCharge7,charge7,maskedCell7_eq]

def unrollAcc7 (c H K s : Nat) : List RayRow → Nat × Bool
  | [] => (0,true)
  | p::ps =>
    let r := unrollRibbon c p.a p.b p.d p.e
    let t := unrollAcc7 c H K s ps
    (slide7 (Nat.mul r (tag7 p)) (Nat.sub (anchor7 p) s) + t.1,
      inDomain7 p && Nat.ble s (anchor7 p) && maskedCharge7 p r H K == p.target && t.2)

theorem acc7_unroll (c H K s : ℕ) (ps : List RayRow) :
    acc7 c H K s ps = unrollAcc7 c H K s ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [acc7,unrollAcc7,maskedCharge7_eq,unrollRibbon_eq,ih,rawPulse]

end Wits.Gaussian.V14.Phase.Window
