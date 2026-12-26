/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.E17ColTree_M

@[expose] public section

noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col.Rc
set_option autoImplicit false
set_option maxRecDepth 20000
theorem q0_ex {R G zp zn sp sn CA CB : ℕ} {k : ℕ → ℕ → ℕ → Bool} (h : q0 R G zp zn sp sn CA CB k = true) :
    ∃ s u, s = (Nat.add sp sn) ∧
      u = (Nat.add (Nat.mul sp sp) (Nat.mul sn sn)) ∧
      q1 R G zp zn sp sn CA CB s u k = true :=
  ⟨_,_,rfl,rfl,h⟩
theorem q1_ex {R G zp zn sp sn CA CB s u : ℕ} {k : ℕ → ℕ → ℕ → Bool} (h : q1 R G zp zn sp sn CA CB s u k = true) :
    ∃ B2 r2, B2 = (Nat.add (Nat.sub u 1000000) (Nat.sub 1000000 u)) ∧
      r2 = (Nat.mul (Nat.mul R 2) (Nat.add s R)) ∧
      q2 R G zp zn sp sn CA CB s u B2 r2 k = true :=
  ⟨_,_,rfl,rfl,h⟩
theorem q2_ex {R G zp zn sp sn CA CB s u B2 r2 : ℕ} {k : ℕ → ℕ → ℕ → Bool} (h : q2 R G zp zn sp sn CA CB s u B2 r2 k = true) :
    ∃ k3p k3n c2, k3p = (Nat.add (Nat.mul sp u) (Nat.mul sn 3000000)) ∧
      k3n = (Nat.add (Nat.mul sp 3000000) (Nat.mul sn u)) ∧
      c2 = (Nat.add B2 r2) ∧
      q3 R G zp zn sp sn CA CB s u k3p k3n B2 r2 c2 k = true :=
  ⟨_,_,_,rfl,rfl,rfl,h⟩
theorem q3_ex {R G zp zn sp sn CA CB s u k3p k3n B2 r2 c2 : ℕ} {k : ℕ → ℕ → ℕ → Bool} (h : q3 R G zp zn sp sn CA CB s u k3p k3n B2 r2 c2 k = true) :
    ∃ uu B3 r3, uu = (Nat.mul u u) ∧
      B3 = (Nat.add (Nat.sub k3p k3n) (Nat.sub k3n k3p)) ∧
      r3 = (Nat.mul (Nat.mul R 3) c2) ∧
      q4 R G zp zn sp sn CA CB s u uu k3p k3n B2 B3 r2 r3 k = true :=
  ⟨_,_,_,rfl,rfl,rfl,h⟩
theorem q4_ex {R G zp zn sp sn CA CB s u uu k3p k3n B2 B3 r2 r3 : ℕ} {k : ℕ → ℕ → ℕ → Bool} (h : q4 R G zp zn sp sn CA CB s u uu k3p k3n B2 B3 r2 r3 k = true) :
    ∃ k4p k4n c3, k4p = (Nat.add uu 3000000000000) ∧
      k4n = (Nat.mul 6000000 u) ∧
      c3 = (Nat.add B3 r3) ∧
      q5 R G zp zn sp sn CA CB s u uu k3p k3n k4p k4n B2 B3 r2 r3 c3 k = true :=
  ⟨_,_,_,rfl,rfl,rfl,h⟩
theorem q5_ex {R G zp zn sp sn CA CB s u uu k3p k3n k4p k4n B2 B3 r2 r3 c3 : ℕ} {k : ℕ → ℕ → ℕ → Bool} (h : q5 R G zp zn sp sn CA CB s u uu k3p k3n k4p k4n B2 B3 r2 r3 c3 k = true) :
    ∃ ke5p ke5n B4 r4, ke5p = (Nat.add uu 15000000000000) ∧
      ke5n = (Nat.mul 10000000 u) ∧
      B4 = (Nat.add (Nat.sub k4p k4n) (Nat.sub k4n k4p)) ∧
      r4 = (Nat.mul (Nat.mul R 4) c3) ∧
      q6 R G zp zn sp sn CA CB s u uu k3p k3n k4p k4n ke5p ke5n B2 B3 B4 r2 r3 r4 k = true :=
  ⟨_,_,_,_,rfl,rfl,rfl,rfl,h⟩
theorem q6_ex {R G zp zn sp sn CA CB s u uu k3p k3n k4p k4n ke5p ke5n B2 B3 B4 r2 r3 r4 : ℕ} {k : ℕ → ℕ → ℕ → Bool} (h : q6 R G zp zn sp sn CA CB s u uu k3p k3n k4p k4n ke5p ke5n B2 B3 B4 r2 r3 r4 k = true) :
    ∃ k5p k5n c4, k5p = (Nat.add (Nat.mul sp ke5p) (Nat.mul sn ke5n)) ∧
      k5n = (Nat.add (Nat.mul sp ke5n) (Nat.mul sn ke5p)) ∧
      c4 = (Nat.add B4 r4) ∧
      q7 R G zp zn sp sn CA CB s u uu k3p k3n k4p k4n k5p k5n B2 B3 B4 r2 r3 r4 c4 k = true :=
  ⟨_,_,_,rfl,rfl,rfl,h⟩
theorem q7_ex {R G zp zn sp sn CA CB s u uu k3p k3n k4p k4n k5p k5n B2 B3 B4 r2 r3 r4 c4 : ℕ} {k : ℕ → ℕ → ℕ → Bool} (h : q7 R G zp zn sp sn CA CB s u uu k3p k3n k4p k4n k5p k5n B2 B3 B4 r2 r3 r4 c4 k = true) :
    ∃ B5 r5, B5 = (Nat.add (Nat.sub k5p k5n) (Nat.sub k5n k5p)) ∧
      r5 = (Nat.mul (Nat.mul R 5) c4) ∧
      q8 R G zp zn sp sn CA CB s u uu k3p k3n k4p k4n k5p k5n B2 B3 B4 B5 r2 r3 r4 r5 k = true :=
  ⟨_,_,rfl,rfl,h⟩
theorem q8_ex {R G zp zn sp sn CA CB s u uu k3p k3n k4p k4n k5p k5n B2 B3 B4 B5 r2 r3 r4 r5 : ℕ} {k : ℕ → ℕ → ℕ → Bool} (h : q8 R G zp zn sp sn CA CB s u uu k3p k3n k4p k4n k5p k5n B2 B3 B4 B5 r2 r3 r4 r5 k = true) :
    ∃ t k6p k6n c5 q2, t = (Nat.add (Nat.mul zp zp) (Nat.mul zn zn)) ∧
      k6p = (Nat.mul u (Nat.add uu 45000000000000)) ∧
      k6n = (Nat.mul 15000000 (Nat.add uu 1000000000000)) ∧
      c5 = (Nat.add B5 r5) ∧
      q2 = (Nat.add (Nat.add (Nat.mul 480000000000 r2) (Nat.mul 80000000 r3)) (Nat.add (Nat.mul 10000 r4) r5)) ∧
      q9 R G zp zn sp sn CA CB s t u uu k3p k3n k4p k4n k5p k5n k6p k6n B2 B3 B4 B5 r3 r4 r5 c5 q2 k = true :=
  ⟨_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,h⟩
theorem q9_ex {R G zp zn sp sn CA CB s t u uu k3p k3n k4p k4n k5p k5n k6p k6n B2 B3 B4 B5 r3 r4 r5 c5 q2 : ℕ} {k : ℕ → ℕ → ℕ → Bool} (h : q9 R G zp zn sp sn CA CB s t u uu k3p k3n k4p k4n k5p k5n k6p k6n B2 B3 B4 B5 r3 r4 r5 c5 q2 k = true) :
    ∃ tt B6 r6, tt = (Nat.mul t t) ∧
      B6 = (Nat.add (Nat.sub k6p k6n) (Nat.sub k6n k6p)) ∧
      r6 = (Nat.mul (Nat.mul R 6) c5) ∧
      q10 R G zp zn sp sn CA CB s t u tt uu k3p k3n k4p k4n k5p k5n k6p k6n B2 B3 B4 B5 B6 r3 r4 r5 r6 q2 k = true :=
  ⟨_,_,_,rfl,rfl,rfl,h⟩
theorem q10_ex {R G zp zn sp sn CA CB s t u tt uu k3p k3n k4p k4n k5p k5n k6p k6n B2 B3 B4 B5 B6 r3 r4 r5 r6 q2 : ℕ} {k : ℕ → ℕ → ℕ → Bool} (h : q10 R G zp zn sp sn CA CB s t u tt uu k3p k3n k4p k4n k5p k5n k6p k6n B2 B3 B4 B5 B6 r3 r4 r5 r6 q2 k = true) :
    ∃ he5p he5n he7p he7n ke7p ke7n c6, he5p = (Nat.add tt 93750000) ∧
      he5n = (Nat.mul 25000 t) ∧
      he7p = (Nat.mul t (Nat.add tt 656250000)) ∧
      he7n = (Nat.mul 52500 (Nat.add tt 31250000)) ∧
      ke7p = (Nat.mul u (Nat.add uu 105000000000000)) ∧
      ke7n = (Nat.mul 21000000 (Nat.add uu 5000000000000)) ∧
      c6 = (Nat.add B6 r6) ∧
      q11 R G zp zn sp sn CA CB s t u tt he5p he5n he7p he7n k3p k3n k4p k4n k5p k5n k6p k6n ke7p ke7n B2 B3 B4 B5 B6 r3 r4 r5 r6 c6 q2 k = true :=
  ⟨_,_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,h⟩
theorem q11_ex {R G zp zn sp sn CA CB s t u tt he5p he5n he7p he7n k3p k3n k4p k4n k5p k5n k6p k6n ke7p ke7n B2 B3 B4 B5 B6 r3 r4 r5 r6 c6 q2 : ℕ} {k : ℕ → ℕ → ℕ → Bool} (h : q11 R G zp zn sp sn CA CB s t u tt he5p he5n he7p he7n k3p k3n k4p k4n k5p k5n k6p k6n ke7p ke7n B2 B3 B4 B5 B6 r3 r4 r5 r6 c6 q2 k = true) :
    ∃ h3p h3n h4p h4n h5p h5n h6p h6n h7p h7n k7p k7n r7, h3p = (Nat.add (Nat.mul zp t) (Nat.mul zn 7500)) ∧
      h3n = (Nat.add (Nat.mul zp 7500) (Nat.mul zn t)) ∧
      h4p = (Nat.add tt 18750000) ∧
      h4n = (Nat.mul 15000 t) ∧
      h5p = (Nat.add (Nat.mul zp he5p) (Nat.mul zn he5n)) ∧
      h5n = (Nat.add (Nat.mul zp he5n) (Nat.mul zn he5p)) ∧
      h6p = (Nat.mul t (Nat.add tt 281250000)) ∧
      h6n = (Nat.mul 37500 (Nat.add tt 6250000)) ∧
      h7p = (Nat.add (Nat.mul zp he7p) (Nat.mul zn he7n)) ∧
      h7n = (Nat.add (Nat.mul zp he7n) (Nat.mul zn he7p)) ∧
      k7p = (Nat.add (Nat.mul sp ke7p) (Nat.mul sn ke7n)) ∧
      k7n = (Nat.add (Nat.mul sp ke7n) (Nat.mul sn ke7p)) ∧
      r7 = (Nat.mul (Nat.mul R 7) c6) ∧
      q12 R G zp zn sp sn CA CB s t u h3p h3n h4p h4n h5p h5n h6p h6n h7p h7n k3p k3n k4p k4n k5p k5n k6p k6n k7p k7n B2 B3 B4 B5 B6 r3 r4 r5 r6 r7 q2 k = true :=
  ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,h⟩
theorem q12_ex {R G zp zn sp sn CA CB s t u h3p h3n h4p h4n h5p h5n h6p h6n h7p h7n k3p k3n k4p k4n k5p k5n k6p k6n k7p k7n B2 B3 B4 B5 B6 r3 r4 r5 r6 r7 q2 : ℕ} {k : ℕ → ℕ → ℕ → Bool} (h : q12 R G zp zn sp sn CA CB s t u h3p h3n h4p h4n h5p h5n h6p h6n h7p h7n k3p k3n k4p k4n k5p k5n k6p k6n k7p k7n B2 B3 B4 B5 B6 r3 r4 r5 r6 r7 q2 k = true) :
    ∃ A3 A4 A5 A6 A7 B7 wp wn sp2 sn2 t2 q3 q4 a3 b3, A3 = (Nat.add (Nat.sub h3p h3n) (Nat.sub h3n h3p)) ∧
      A4 = (Nat.add (Nat.sub h4p h4n) (Nat.sub h4n h4p)) ∧
      A5 = (Nat.add (Nat.sub h5p h5n) (Nat.sub h5n h5p)) ∧
      A6 = (Nat.add (Nat.sub h6p h6n) (Nat.sub h6n h6p)) ∧
      A7 = (Nat.add (Nat.sub h7p h7n) (Nat.sub h7n h7p)) ∧
      B7 = (Nat.add (Nat.sub k7p k7n) (Nat.sub k7n k7p)) ∧
      wp = (Nat.add (Nat.mul zp sp) (Nat.mul zn sn)) ∧
      wn = (Nat.add (Nat.mul zp sn) (Nat.mul zn sp)) ∧
      sp2 = (Nat.mul 20 sp) ∧
      sn2 = (Nat.mul 20 sn) ∧
      t2 = (Nat.mul 20 t) ∧
      q3 = (Nat.add (Nat.add (Nat.mul 480000000000 r3) (Nat.mul 80000000 r4)) (Nat.add (Nat.mul 10000 r5) r6)) ∧
      q4 = (Nat.add (Nat.add (Nat.mul 480000000000 r4) (Nat.mul 80000000 r5)) (Nat.add (Nat.mul 10000 r6) r7)) ∧
      a3 = (Nat.land (Nat.shiftRight CA 168) 72057594037927935) ∧
      b3 = (Nat.land (Nat.shiftRight CB 168) 72057594037927935) ∧
      q13 R G zp zn CA CB s t u h3p h3n h4p h4n h5p h5n h6p h6n h7p h7n k3p k3n k4p k4n k5p k5n k6p k6n k7p k7n B2 A3 B3 A4 B4 A5 B5 A6 B6 A7 B7 wp wn sp2 sn2 t2 r7 q2 q3 q4 a3 b3 k = true :=
  ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,h⟩
theorem q13_ex {R G zp zn CA CB s t u h3p h3n h4p h4n h5p h5n h6p h6n h7p h7n k3p k3n k4p k4n k5p k5n k6p k6n k7p k7n B2 A3 B3 A4 B4 A5 B5 A6 B6 A7 B7 wp wn sp2 sn2 t2 r7 q2 q3 q4 a3 b3 : ℕ} {k : ℕ → ℕ → ℕ → Bool} (h : q13 R G zp zn CA CB s t u h3p h3n h4p h4n h5p h5n h6p h6n h7p h7n k3p k3n k4p k4n k5p k5n k6p k6n k7p k7n B2 A3 B3 A4 B4 A5 B5 A6 B6 A7 B7 wp wn sp2 sn2 t2 r7 q2 q3 q4 a3 b3 k = true) :
    ∃ z Pp Pn ep en dx c7 l0p0 l0n0 g0p0 g0n0 l0p1 l0n1 g0p1 g0n1 l0p2 l0n2 g0p2 g0n2 l0p3 l0n3 g0p3 g0n3 w3 w4 o2 o3 o4 a1 a2 b1 b2 lo, z = (Nat.add zp zn) ∧
      Pp = (Nat.mul G wp) ∧
      Pn = (Nat.mul G (Nat.add wn 50000)) ∧
      ep = (Nat.add wp (Nat.mul zp G)) ∧
      en = (Nat.add wn (Nat.add (Nat.mul zn G) 50000)) ∧
      dx = (Nat.mul R (Nat.add (Nat.mul 2 s) R)) ∧
      c7 = (Nat.add B7 r7) ∧
      l0p0 = (Nat.add (Nat.add (Nat.mul h3p u) (Nat.mul h3n 1000000)) (Nat.add (Nat.mul sp2 h4p) (Nat.mul sn2 h4n))) ∧
      l0n0 = (Nat.add (Nat.add (Nat.mul h3n u) (Nat.mul h3p 1000000)) (Nat.add (Nat.mul sp2 h4n) (Nat.mul sn2 h4p))) ∧
      g0p0 = (Nat.add (Nat.add (Nat.mul t2 k3p) (Nat.mul 50000 k3n)) (Nat.add (Nat.mul zp k4p) (Nat.mul zn k4n))) ∧
      g0n0 = (Nat.add (Nat.add (Nat.mul t2 k3n) (Nat.mul 50000 k3p)) (Nat.add (Nat.mul zp k4n) (Nat.mul zn k4p))) ∧
      l0p1 = (Nat.add (Nat.add (Nat.mul h4p u) (Nat.mul h4n 1000000)) (Nat.add (Nat.mul sp2 h5p) (Nat.mul sn2 h5n))) ∧
      l0n1 = (Nat.add (Nat.add (Nat.mul h4n u) (Nat.mul h4p 1000000)) (Nat.add (Nat.mul sp2 h5n) (Nat.mul sn2 h5p))) ∧
      g0p1 = (Nat.add (Nat.add (Nat.mul t2 k4p) (Nat.mul 50000 k4n)) (Nat.add (Nat.mul zp k5p) (Nat.mul zn k5n))) ∧
      g0n1 = (Nat.add (Nat.add (Nat.mul t2 k4n) (Nat.mul 50000 k4p)) (Nat.add (Nat.mul zp k5n) (Nat.mul zn k5p))) ∧
      l0p2 = (Nat.add (Nat.add (Nat.mul h5p u) (Nat.mul h5n 1000000)) (Nat.add (Nat.mul sp2 h6p) (Nat.mul sn2 h6n))) ∧
      l0n2 = (Nat.add (Nat.add (Nat.mul h5n u) (Nat.mul h5p 1000000)) (Nat.add (Nat.mul sp2 h6n) (Nat.mul sn2 h6p))) ∧
      g0p2 = (Nat.add (Nat.add (Nat.mul t2 k5p) (Nat.mul 50000 k5n)) (Nat.add (Nat.mul zp k6p) (Nat.mul zn k6n))) ∧
      g0n2 = (Nat.add (Nat.add (Nat.mul t2 k5n) (Nat.mul 50000 k5p)) (Nat.add (Nat.mul zp k6n) (Nat.mul zn k6p))) ∧
      l0p3 = (Nat.add (Nat.add (Nat.mul h6p u) (Nat.mul h6n 1000000)) (Nat.add (Nat.mul sp2 h7p) (Nat.mul sn2 h7n))) ∧
      l0n3 = (Nat.add (Nat.add (Nat.mul h6n u) (Nat.mul h6p 1000000)) (Nat.add (Nat.mul sp2 h7n) (Nat.mul sn2 h7p))) ∧
      g0p3 = (Nat.add (Nat.add (Nat.mul t2 k6p) (Nat.mul 50000 k6n)) (Nat.add (Nat.mul zp k7p) (Nat.mul zn k7n))) ∧
      g0n3 = (Nat.add (Nat.add (Nat.mul t2 k6n) (Nat.mul 50000 k6p)) (Nat.add (Nat.mul zp k7n) (Nat.mul zn k7p))) ∧
      w3 = (Nat.add (Nat.add (Nat.mul 60000000 A3) (Nat.mul 200000 A4)) (Nat.add (Nat.mul 500 A5) A6)) ∧
      w4 = (Nat.add (Nat.add (Nat.mul 60000000 A4) (Nat.mul 200000 A5)) (Nat.add (Nat.mul 500 A6) A7)) ∧
      o2 = (Nat.add (Nat.add (Nat.add (Nat.mul 480000000000 B2) (Nat.mul 80000000 B3)) (Nat.add (Nat.mul 10000 B4) B5)) q2) ∧
      o3 = (Nat.add (Nat.add (Nat.add (Nat.mul 480000000000 B3) (Nat.mul 80000000 B4)) (Nat.add (Nat.mul 10000 B5) B6)) q3) ∧
      o4 = (Nat.add (Nat.add (Nat.add (Nat.mul 480000000000 B4) (Nat.mul 80000000 B5)) (Nat.add (Nat.mul 10000 B6) B7)) q4) ∧
      a1 = (Nat.land (Nat.shiftRight CA 56) 72057594037927935) ∧
      a2 = (Nat.land (Nat.shiftRight CA 112) 72057594037927935) ∧
      b1 = (Nat.land (Nat.shiftRight CB 56) 72057594037927935) ∧
      b2 = (Nat.land (Nat.shiftRight CB 112) 72057594037927935) ∧
      lo = (Nat.div 281474976710656 (Nat.add a3 (Nat.sub b3 a3))) ∧
      q14 R CA CB z s t u h3p h3n h4p h4n h5p h5n k3p k3n k4p k4n k5p k5n B2 A3 A4 A5 Pp Pn ep en dx l0p0 l0n0 g0p0 g0n0 l0p1 l0n1 g0p1 g0n1 l0p2 l0n2 g0p2 g0n2 l0p3 l0n3 g0p3 g0n3 w3 w4 q2 q3 q4 o2 o3 o4 a1 a2 b1 b2 lo k = true :=
  ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,h⟩
theorem q14_ex {R CA CB z s t u h3p h3n h4p h4n h5p h5n k3p k3n k4p k4n k5p k5n B2 A3 A4 A5 Pp Pn ep en dx l0p0 l0n0 g0p0 g0n0 l0p1 l0n1 g0p1 g0n1 l0p2 l0n2 g0p2 g0n2 l0p3 l0n3 g0p3 g0n3 w3 w4 q2 q3 q4 o2 o3 o4 a1 a2 b1 b2 lo : ℕ} {k : ℕ → ℕ → ℕ → Bool} (h : q14 R CA CB z s t u h3p h3n h4p h4n h5p h5n k3p k3n k4p k4n k5p k5n B2 A3 A4 A5 Pp Pn ep en dx l0p0 l0n0 g0p0 g0n0 l0p1 l0n1 g0p1 g0n1 l0p2 l0n2 g0p2 g0n2 l0p3 l0n3 g0p3 g0n3 w3 w4 q2 q3 q4 o2 o3 o4 a1 a2 b1 b2 lo k = true) :
    ∃ A2 p d l1p0 l1n0 g1p0 g1n0 l1p1 l1n1 g1p1 g1n1 l1p2 l1n2 g1p2 g1n2 l1p3 l1n3 g1p3 g1n3 z1 z2 s1 s2 EE ML rho e1 e0, A2 = (Nat.add (Nat.sub t 2500) (Nat.sub 2500 t)) ∧
      p = (Nat.add (Nat.sub Pp Pn) (Nat.sub Pn Pp)) ∧
      d = (Nat.add (Nat.mul R (Nat.add (Nat.sub ep en) (Nat.sub en ep))) (Nat.mul z (Nat.mul R R))) ∧
      l1p0 = (Nat.add l0p0 (Nat.add (Nat.mul Pp 2500) (Nat.mul Pn t))) ∧
      l1n0 = (Nat.add l0n0 (Nat.add (Nat.mul Pp t) (Nat.mul Pn 2500))) ∧
      g1p0 = (Nat.add g0p0 (Nat.add (Nat.mul Pp 1000000) (Nat.mul Pn u))) ∧
      g1n0 = (Nat.add g0n0 (Nat.add (Nat.mul Pp u) (Nat.mul Pn 1000000))) ∧
      l1p1 = (Nat.add l0p1 (Nat.add (Nat.mul Pp h3n) (Nat.mul Pn h3p))) ∧
      l1n1 = (Nat.add l0n1 (Nat.add (Nat.mul Pp h3p) (Nat.mul Pn h3n))) ∧
      g1p1 = (Nat.add g0p1 (Nat.add (Nat.mul Pp k3n) (Nat.mul Pn k3p))) ∧
      g1n1 = (Nat.add g0n1 (Nat.add (Nat.mul Pp k3p) (Nat.mul Pn k3n))) ∧
      l1p2 = (Nat.add l0p2 (Nat.add (Nat.mul Pp h4n) (Nat.mul Pn h4p))) ∧
      l1n2 = (Nat.add l0n2 (Nat.add (Nat.mul Pp h4p) (Nat.mul Pn h4n))) ∧
      g1p2 = (Nat.add g0p2 (Nat.add (Nat.mul Pp k4n) (Nat.mul Pn k4p))) ∧
      g1n2 = (Nat.add g0n2 (Nat.add (Nat.mul Pp k4p) (Nat.mul Pn k4n))) ∧
      l1p3 = (Nat.add l0p3 (Nat.add (Nat.mul Pp h5n) (Nat.mul Pn h5p))) ∧
      l1n3 = (Nat.add l0n3 (Nat.add (Nat.mul Pp h5p) (Nat.mul Pn h5n))) ∧
      g1p3 = (Nat.add g0p3 (Nat.add (Nat.mul Pp k5n) (Nat.mul Pn k5p))) ∧
      g1n3 = (Nat.add g0n3 (Nat.add (Nat.mul Pp k5p) (Nat.mul Pn k5n))) ∧
      z1 = (Nat.add (Nat.succ (Nat.div (Nat.mul w3 16777216) 15000000000000)) a1) ∧
      z2 = (Nat.add (Nat.succ (Nat.div (Nat.mul w4 16777216) 750000000000000)) a2) ∧
      s1 = (Nat.add (Nat.succ (Nat.div (Nat.mul o3 16777216) 960000000000000000000)) b1) ∧
      s2 = (Nat.add (Nat.succ (Nat.div (Nat.mul o4 16777216) 960000000000000000000000)) b2) ∧
      EE = (Nat.add (Nat.mul 50 (Nat.mul a1 (Nat.add B2 dx))) (Nat.mul 50000 (Nat.mul a2 (Nat.add s R)))) ∧
      ML = (Nat.add (Nat.mul w3 dx) (Nat.mul w4 (Nat.mul 20 R))) ∧
      rho = (Nat.sub 16870002 lo) ∧
      e1 = (Nat.succ (Nat.div (Nat.mul (Nat.mul (Nat.add 2000000 dx) dx) 16777216) 4000000000000)) ∧
      e0 = (Nat.succ (Nat.div (Nat.mul (Nat.mul (Nat.add 1000000 dx) dx) 16777216) 1000000000000)) ∧
      q15 CA CB z A2 A3 A4 A5 Pp Pn p d l0p0 l0n0 l1p0 l1n0 g0p0 g0n0 g1p0 g1n0 l0p1 l0n1 l1p1 l1n1 g0p1 g0n1 g1p1 g1n1 l0p2 l0n2 l1p2 l1n2 g0p2 g0n2 g1p2 g1n2 l0p3 l0n3 l1p3 l1n3 g0p3 g0n3 g1p3 g1n3 q2 q3 q4 o2 b1 b2 z1 z2 s1 s2 EE ML lo rho e1 e0 k = true :=
  ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,h⟩
theorem q15_ex {CA CB z A2 A3 A4 A5 Pp Pn p d l0p0 l0n0 l1p0 l1n0 g0p0 g0n0 g1p0 g1n0 l0p1 l0n1 l1p1 l1n1 g0p1 g0n1 g1p1 g1n1 l0p2 l0n2 l1p2 l1n2 g0p2 g0n2 g1p2 g1n2 l0p3 l0n3 l1p3 l1n3 g0p3 g0n3 g1p3 g1n3 q2 q3 q4 o2 b1 b2 z1 z2 s1 s2 EE ML lo rho e1 e0 : ℕ} {k : ℕ → ℕ → ℕ → Bool} (h : q15 CA CB z A2 A3 A4 A5 Pp Pn p d l0p0 l0n0 l1p0 l1n0 g0p0 g0n0 g1p0 g1n0 l0p1 l0n1 l1p1 l1n1 g0p1 g0n1 g1p1 g1n1 l0p2 l0n2 l1p2 l1n2 g0p2 g0n2 g1p2 g1n2 l0p3 l0n3 l1p3 l1n3 g0p3 g0n3 g1p3 g1n3 q2 q3 q4 o2 b1 b2 z1 z2 s1 s2 EE ML lo rho e1 e0 k = true) :
    ∃ m WL0 WL1 WR0 WR1 w2 a0 b0 kap FF MR mid th1 th0, m = (Nat.add p d) ∧
      WL0 = (Nat.add (Nat.add (Nat.mul 60000000 (Nat.add (Nat.sub l0p0 l0n0) (Nat.sub l0n0 l0p0))) (Nat.mul 200000 (Nat.add (Nat.sub l0p1 l0n1) (Nat.sub l0n1 l0p1)))) (Nat.add (Nat.mul 500 (Nat.add (Nat.sub l0p2 l0n2) (Nat.sub l0n2 l0p2))) (Nat.add (Nat.sub l0p3 l0n3) (Nat.sub l0n3 l0p3)))) ∧
      WL1 = (Nat.add (Nat.add (Nat.mul 60000000 (Nat.add (Nat.sub l1p0 l1n0) (Nat.sub l1n0 l1p0))) (Nat.mul 200000 (Nat.add (Nat.sub l1p1 l1n1) (Nat.sub l1n1 l1p1)))) (Nat.add (Nat.mul 500 (Nat.add (Nat.sub l1p2 l1n2) (Nat.sub l1n2 l1p2))) (Nat.add (Nat.sub l1p3 l1n3) (Nat.sub l1n3 l1p3)))) ∧
      WR0 = (Nat.add (Nat.add (Nat.mul 480000000000 (Nat.add (Nat.sub g0p0 g0n0) (Nat.sub g0n0 g0p0))) (Nat.mul 80000000 (Nat.add (Nat.sub g0p1 g0n1) (Nat.sub g0n1 g0p1)))) (Nat.add (Nat.mul 10000 (Nat.add (Nat.sub g0p2 g0n2) (Nat.sub g0n2 g0p2))) (Nat.add (Nat.sub g0p3 g0n3) (Nat.sub g0n3 g0p3)))) ∧
      WR1 = (Nat.add (Nat.add (Nat.mul 480000000000 (Nat.add (Nat.sub g1p0 g1n0) (Nat.sub g1n0 g1p0))) (Nat.mul 80000000 (Nat.add (Nat.sub g1p1 g1n1) (Nat.sub g1n1 g1p1)))) (Nat.add (Nat.mul 10000 (Nat.add (Nat.sub g1p2 g1n2) (Nat.sub g1n2 g1p2))) (Nat.add (Nat.sub g1p3 g1n3) (Nat.sub g1n3 g1p3)))) ∧
      w2 = (Nat.add (Nat.add (Nat.mul 60000000 A2) (Nat.mul 200000 A3)) (Nat.add (Nat.mul 500 A4) A5)) ∧
      a0 = (Nat.land CA 72057594037927935) ∧
      b0 = (Nat.land CB 72057594037927935) ∧
      kap = (Nat.succ (Nat.div (Nat.mul 55 (Nat.add (Nat.mul z1 s2) (Nat.mul z2 s1))) 167772160000)) ∧
      FF = (Nat.add (Nat.mul 20000 (Nat.mul b1 A2)) (Nat.mul 1000000 (Nat.mul b2 z))) ∧
      MR = (Nat.add (Nat.mul q3 (Nat.mul 20 A2)) (Nat.mul q4 z)) ∧
      mid = (Nat.add lo 16870002) ∧
      th1 = (Nat.add rho (Nat.succ (Nat.div (Nat.mul e1 33740004) 16777216))) ∧
      th0 = (Nat.add rho (Nat.succ (Nat.div (Nat.mul e0 33740004) 16777216))) ∧
      q16 Pp Pn p d m l0p0 l0n0 l1p0 l1n0 g0p0 g0n0 g1p0 g1n0 l0p1 l0n1 l1p1 l1n1 g0p1 g0n1 g1p1 g1n1 l0p2 l0n2 l1p2 l1n2 g0p2 g0n2 g1p2 g1n2 l0p3 l0n3 l1p3 l1n3 g0p3 g0n3 g1p3 g1n3 WL0 WL1 WR0 WR1 w2 q2 o2 a0 b0 kap EE FF ML MR mid e1 e0 th1 th0 k = true :=
  ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,h⟩
theorem q16_ex {Pp Pn p d m l0p0 l0n0 l1p0 l1n0 g0p0 g0n0 g1p0 g1n0 l0p1 l0n1 l1p1 l1n1 g0p1 g0n1 g1p1 g1n1 l0p2 l0n2 l1p2 l1n2 g0p2 g0n2 g1p2 g1n2 l0p3 l0n3 l1p3 l1n3 g0p3 g0n3 g1p3 g1n3 WL0 WL1 WR0 WR1 w2 q2 o2 a0 b0 kap EE FF ML MR mid e1 e0 th1 th0 : ℕ} {k : ℕ → ℕ → ℕ → Bool} (h : q16 Pp Pn p d m l0p0 l0n0 l1p0 l1n0 g0p0 g0n0 g1p0 g1n0 l0p1 l0n1 l1p1 l1n1 g0p1 g0n1 g1p1 g1n1 l0p2 l0n2 l1p2 l1n2 g0p2 g0n2 g1p2 g1n2 l0p3 l0n3 l1p3 l1n3 g0p3 g0n3 g1p3 g1n3 WL0 WL1 WR0 WR1 w2 q2 o2 a0 b0 kap EE FF ML MR mid e1 e0 th1 th0 k = true) :
    ∃ VL0 VL1 VR0 VR1 DL0 DL1 DR0 DR1 mu1 mu0, VL0 = (Nat.succ (Nat.div (Nat.mul WL0 16777216) 15000000000000000000)) ∧
      VL1 = (Nat.succ (Nat.div (Nat.mul WL1 16777216) 15000000000000000000)) ∧
      VR0 = (Nat.succ (Nat.div (Nat.mul WR0 16777216) 48000000000000000000000000)) ∧
      VR1 = (Nat.succ (Nat.div (Nat.mul WR1 16777216) 48000000000000000000000000)) ∧
      DL0 = (Nat.add (Nat.succ (Nat.div (Nat.mul ML 16777216) 15000000000000000000)) (Nat.add (Nat.succ (Nat.div EE 50000000)) kap)) ∧
      DL1 = (Nat.add (Nat.succ (Nat.div (Nat.mul (Nat.add ML (Nat.mul w2 d)) 16777216) 15000000000000000000)) (Nat.add (Nat.succ (Nat.div (Nat.add EE (Nat.mul a0 m)) 50000000)) kap)) ∧
      DR0 = (Nat.add (Nat.succ (Nat.div (Nat.mul MR 16777216) 48000000000000000000000000)) (Nat.add (Nat.succ (Nat.div FF 50000000)) kap)) ∧
      DR1 = (Nat.add (Nat.succ (Nat.div (Nat.mul (Nat.add MR (Nat.add (Nat.mul o2 d) (Nat.mul q2 p))) 16777216) 48000000000000000000000000)) (Nat.add (Nat.succ (Nat.div (Nat.add FF (Nat.mul b0 m)) 50000000)) kap)) ∧
      mu1 = (Nat.add mid th1) ∧
      mu0 = (Nat.add mid th0) ∧
      q17 Pp Pn p d m l0p0 l0n0 l1p0 l1n0 g0p0 g0n0 g1p0 g1n0 l0p1 l0n1 l1p1 l1n1 g0p1 g0n1 g1p1 g1n1 l0p2 l0n2 l1p2 l1n2 g0p2 g0n2 g1p2 g1n2 l0p3 l0n3 l1p3 l1n3 g0p3 g0n3 g1p3 g1n3 WL0 WL1 WR0 WR1 VL0 VL1 VR0 VR1 DL0 DL1 DR0 DR1 mid e1 e0 th1 th0 mu1 mu0 k = true :=
  ⟨_,_,_,_,_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,h⟩
theorem q17_ex {Pp Pn p d m l0p0 l0n0 l1p0 l1n0 g0p0 g0n0 g1p0 g1n0 l0p1 l0n1 l1p1 l1n1 g0p1 g0n1 g1p1 g1n1 l0p2 l0n2 l1p2 l1n2 g0p2 g0n2 g1p2 g1n2 l0p3 l0n3 l1p3 l1n3 g0p3 g0n3 g1p3 g1n3 WL0 WL1 WR0 WR1 VL0 VL1 VR0 VR1 DL0 DL1 DR0 DR1 mid e1 e0 th1 th0 mu1 mu0 : ℕ} {k : ℕ → ℕ → ℕ → Bool} (h : q17 Pp Pn p d m l0p0 l0n0 l1p0 l1n0 g0p0 g0n0 g1p0 g1n0 l0p1 l0n1 l1p1 l1n1 g0p1 g0n1 g1p1 g1n1 l0p2 l0n2 l1p2 l1n2 g0p2 g0n2 g1p2 g1n2 l0p3 l0n3 l1p3 l1n3 g0p3 g0n3 g1p3 g1n3 WL0 WL1 WR0 WR1 VL0 VL1 VR0 VR1 DL0 DL1 DR0 DR1 mid e1 e0 th1 th0 mu1 mu0 k = true) :
    ∃ mc0 mc1 mc2 mc3 md0 md1 md2 md3 x1 y1 v1 j1 x0 y0 v0 j0, mc0 = (Nat.mul mid 8192000000) ∧
      mc1 = (Nat.mul mid 163840000) ∧
      mc2 = (Nat.mul mid 3276800) ∧
      mc3 = (Nat.mul mid 65536) ∧
      md0 = (Nat.mul mid 1000000000) ∧
      md1 = (Nat.mul mid 1000000) ∧
      md2 = (Nat.mul mid 1000) ∧
      md3 = (Nat.mul mid 1) ∧
      x1 = (Nat.succ (Nat.div (Nat.add (Nat.mul e1 p) (Nat.mul (Nat.add 16777216 e1) d)) 50000000)) ∧
      y1 = (Nat.succ (Nat.div (Nat.add (Nat.mul th1 VL1) (Nat.mul mu1 DL1)) 33554432)) ∧
      v1 = (Nat.succ (Nat.div (Nat.add (Nat.mul th1 VR0) (Nat.mul mu1 DR0)) 33554432)) ∧
      j1 = (Nat.add (Nat.succ (Nat.div (Nat.mul (Nat.add 16777216 e1) m) 50000000)) (Nat.succ (Nat.div (Nat.mul 102 (Nat.mul mu1 (Nat.add (Nat.add VL1 DL1) (Nat.add VR0 DR0)))) 335544320000))) ∧
      x0 = (Nat.succ (Nat.div (Nat.add (Nat.mul e0 p) (Nat.mul (Nat.add 16777216 e0) d)) 50000000)) ∧
      y0 = (Nat.succ (Nat.div (Nat.add (Nat.mul th0 VL0) (Nat.mul mu0 DL0)) 33554432)) ∧
      v0 = (Nat.succ (Nat.div (Nat.add (Nat.mul th0 VR1) (Nat.mul mu0 DR1)) 33554432)) ∧
      j0 = (Nat.add (Nat.succ (Nat.div (Nat.mul (Nat.add 16777216 e0) m) 50000000)) (Nat.succ (Nat.div (Nat.mul 102 (Nat.mul mu0 (Nat.add (Nat.add VL0 DL0) (Nat.add VR1 DR1)))) 335544320000))) ∧
      q18 Pp Pn p l0p0 l0n0 l1p0 l1n0 g0p0 g0n0 g1p0 g1n0 l0p1 l0n1 l1p1 l1n1 g0p1 g0n1 g1p1 g1n1 l0p2 l0n2 l1p2 l1n2 g0p2 g0n2 g1p2 g1n2 l0p3 l0n3 l1p3 l1n3 g0p3 g0n3 g1p3 g1n3 WL0 WL1 WR0 WR1 mid mc0 mc1 mc2 mc3 md0 md1 md2 md3 x1 y1 v1 j1 x0 y0 v0 j0 k = true :=
  ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,h⟩
theorem q18_ex {Pp Pn p l0p0 l0n0 l1p0 l1n0 g0p0 g0n0 g1p0 g1n0 l0p1 l0n1 l1p1 l1n1 g0p1 g0n1 g1p1 g1n1 l0p2 l0n2 l1p2 l1n2 g0p2 g0n2 g1p2 g1n2 l0p3 l0n3 l1p3 l1n3 g0p3 g0n3 g1p3 g1n3 WL0 WL1 WR0 WR1 mid mc0 mc1 mc2 mc3 md0 md1 md2 md3 x1 y1 v1 j1 x0 y0 v0 j0 : ℕ} {k : ℕ → ℕ → ℕ → Bool} (h : q18 Pp Pn p l0p0 l0n0 l1p0 l1n0 g0p0 g0n0 g1p0 g1n0 l0p1 l0n1 l1p1 l1n1 g0p1 g0n1 g1p1 g1n1 l0p2 l0n2 l1p2 l1n2 g0p2 g0n2 g1p2 g1n2 l0p3 l0n3 l1p3 l1n3 g0p3 g0n3 g1p3 g1n3 WL0 WL1 WR0 WR1 mid mc0 mc1 mc2 mc3 md0 md1 md2 md3 x1 y1 v1 j1 x0 y0 v0 j0 k = true) :
    ∃ K1 K0 ok, K1 = (Nat.add (Nat.sub (Nat.add 1393796574908163946345982392040522594136121 (Nat.mul mc3 l1p3)) (Nat.mul mc3 l1n3)) (Nat.shiftLeft (Nat.add (Nat.sub (Nat.add 1393796574908163946345982392040522594136121 (Nat.mul Pp 1180591620717411303449)) (Nat.mul Pn 1180591620717411303449)) (Nat.shiftLeft (Nat.add (Nat.sub (Nat.add 1393796574908163946345982392040522594136121 (Nat.mul mc0 l1p0)) (Nat.mul mc0 l1n0)) (Nat.shiftLeft (Nat.add (Nat.sub (Nat.add 1393796574908163946345982392040522594136121 (Nat.mul mc1 l1p1)) (Nat.mul mc1 l1n1)) (Nat.shiftLeft (Nat.add (Nat.sub (Nat.add 1393796574908163946345982392040522594136121 (Nat.mul mc2 l1p2)) (Nat.mul mc2 l1n2)) (Nat.shiftLeft (Nat.add 1393796574908163946345982392040522594136121 (Nat.shiftLeft (Nat.add (Nat.sub (Nat.add 1393796574908163946345982392040522594136121 (Nat.mul md0 g0p0)) (Nat.mul md0 g0n0)) (Nat.shiftLeft (Nat.add (Nat.sub (Nat.add 1393796574908163946345982392040522594136121 (Nat.mul md1 g0p1)) (Nat.mul md1 g0n1)) (Nat.shiftLeft (Nat.add (Nat.sub (Nat.add 1393796574908163946345982392040522594136121 (Nat.mul md2 g0p2)) (Nat.mul md2 g0n2)) (Nat.shiftLeft (Nat.add (Nat.sub (Nat.add 1393796574908163946345982392040522594136121 (Nat.mul md3 g0p3)) (Nat.mul md3 g0n3)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.mul x1 1180591620717411303449) 1393796574908163946345982392040522594136121) (Nat.shiftLeft (Nat.add (Nat.add (Nat.mul y1 1180591620717411303449) 1393796574908163946345982392040522594136121) (Nat.shiftLeft (Nat.add (Nat.add (Nat.mul v1 1180591620717411303449) 1393796574908163946345982392040522594136121) (Nat.shiftLeft (Nat.add (Nat.mul j1 1180591620717411303449) 1393796574908163946345982392040522594136121) 288)) 288)) 288)) 288)) 288)) 288)) 288)) 288)) 288)) 288)) 288)) 288)) 288)) ∧
      K0 = (Nat.add (Nat.sub (Nat.add 1393796574908163946345982392040522594136121 (Nat.mul mc3 l0p3)) (Nat.mul mc3 l0n3)) (Nat.shiftLeft (Nat.add (Nat.sub (Nat.add 1393796574908163946345982392040522594136121 (Nat.mul Pp 1180591620717411303449)) (Nat.mul Pn 1180591620717411303449)) (Nat.shiftLeft (Nat.add (Nat.sub (Nat.add 1393796574908163946345982392040522594136121 (Nat.mul mc0 l0p0)) (Nat.mul mc0 l0n0)) (Nat.shiftLeft (Nat.add (Nat.sub (Nat.add 1393796574908163946345982392040522594136121 (Nat.mul mc1 l0p1)) (Nat.mul mc1 l0n1)) (Nat.shiftLeft (Nat.add (Nat.sub (Nat.add 1393796574908163946345982392040522594136121 (Nat.mul mc2 l0p2)) (Nat.mul mc2 l0n2)) (Nat.shiftLeft (Nat.add 1393796574908163946345982392040522594136121 (Nat.shiftLeft (Nat.add (Nat.sub (Nat.add 1393796574908163946345982392040522594136121 (Nat.mul md0 g1p0)) (Nat.mul md0 g1n0)) (Nat.shiftLeft (Nat.add (Nat.sub (Nat.add 1393796574908163946345982392040522594136121 (Nat.mul md1 g1p1)) (Nat.mul md1 g1n1)) (Nat.shiftLeft (Nat.add (Nat.sub (Nat.add 1393796574908163946345982392040522594136121 (Nat.mul md2 g1p2)) (Nat.mul md2 g1n2)) (Nat.shiftLeft (Nat.add (Nat.sub (Nat.add 1393796574908163946345982392040522594136121 (Nat.mul md3 g1p3)) (Nat.mul md3 g1n3)) (Nat.shiftLeft (Nat.add (Nat.add (Nat.mul x0 1180591620717411303449) 1393796574908163946345982392040522594136121) (Nat.shiftLeft (Nat.add (Nat.add (Nat.mul y0 1180591620717411303449) 1393796574908163946345982392040522594136121) (Nat.shiftLeft (Nat.add (Nat.add (Nat.mul v0 1180591620717411303449) 1393796574908163946345982392040522594136121) (Nat.shiftLeft (Nat.add (Nat.mul j0 1180591620717411303449) 1393796574908163946345982392040522594136121) 288)) 288)) 288)) 288)) 288)) 288)) 288)) 288)) 288)) 288)) 288)) 288)) 288)) ∧
      ok = (Nat.add (Nat.mul mid (Nat.add (Nat.mul 65536 (Nat.add WL0 WL1)) (Nat.add WR0 WR1))) (Nat.mul 1180591620717411303449 (Nat.add p (Nat.add (Nat.add (Nat.add x1 y1) (Nat.add v1 j1)) (Nat.add (Nat.add x0 y0) (Nat.add v0 j0)))))) ∧
      q19 K1 K0 ok k = true :=
  ⟨_,_,_,rfl,rfl,rfl,h⟩
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col.Rc
