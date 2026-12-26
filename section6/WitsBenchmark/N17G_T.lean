/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.N17R
public import WitsBenchmark.E17CertBoxOK

@[expose] public section

/-! Fast E.17: the whole test of a group. The signs of the numbers of an interval, the rows of the two books, the plan. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Fast
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Wits.Gaussian.V14.Staircase.Central77
open Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
open Col (seqN seqN_eq BT colV claim zle)
open Risk (RT)
open Red (nt nt_eq zs zs_eq mx mx_eq cond_iff zle_iff blt_iff ble_iff ctxN ctxN_ok msk grd rep geT geT_ok msk_eq V V_rep per per_six per_add per_le p6 bz okB inR_ok
  pkL pkH chunkT chunkT_ok getF getF_eq fd_field slot_lt field_eq inRI)
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-! `_root_.cond` is written out: with the whole of Mathlib loaded the opened namespaces contain other constants called `cond`. -/

/-! ### Signs -/
theorem le_nt (z : ℤ) : z ≤ ((nt z:ℕ):ℤ) := by
  rcases le_total 0 z with h|h
  · exact (nt_eq h).ge
  exact h.trans (Int.natCast_nonneg _)
theorem j1N_eq (z : ℤ) : ((j1N z:ℕ):ℤ) = if 32505856000 ≤ z then 9646899200 else 8808038400 := by
  unfold j1N
  cases h : zle 32505856000 z
  · rw [if_neg (fun hh => by rw [zle_iff.mpr hh] at h;exact Bool.noConfusion h)];rfl
  rw [if_pos (zle_iff.mp h)];rfl
theorem j2N_eq (z : ℤ) : ((j2N z:ℕ):ℤ) = if 13526630400 ≤ z then 1279262720 else 2097152000 := by
  unfold j2N
  cases h : zle 13526630400 z
  · rw [if_neg (fun hh => by rw [zle_iff.mpr hh] at h;exact Bool.noConfusion h)];rfl
  rw [if_pos (zle_iff.mp h)];rfl
def signN (C : FN) (x : Env) : Bool :=
  _root_.cond (zle 0 (x.k.c.lo)) ( _root_.cond (zle 0 (x.k.c.hi)) ( _root_.cond (zle 0 (x.k.l.lo)) ( _root_.cond (zle 0 (x.k.l.hi)) (
  _root_.cond (zle 0 (x.k.r.lo)) ( _root_.cond (zle 0 (x.k.r.hi)) ( _root_.cond (zle 0 (x.k.va.lo)) ( _root_.cond (zle 0 (x.k.va.hi)) (
  _root_.cond (zle 0 (x.k.vb.lo)) ( _root_.cond (zle 0 (x.k.vb.hi)) ( _root_.cond (zle 0 (x.k.piece.lo)) ( _root_.cond (zle 0 (x.k.piece.hi)) (
  _root_.cond (zle x.k.tau.hi 68719476736) ( _root_.cond (zle 0 (x.k.Bm)) ( _root_.cond (zle 0 (x.k.E)) ( _root_.cond (zle 0 (x.k.q₁)) (
  _root_.cond (zle 0 (x.k.q₂)) ( _root_.cond (zle 0 (x.k.q₃)) ( _root_.cond (zle 0 (x.east.lo)) ( _root_.cond (zle 0 (x.east.hi)) (
  _root_.cond (zle 0 (x.west.lo)) ( _root_.cond (zle 0 (x.west.hi)) ( _root_.cond (zle 0 (x.VL)) ( _root_.cond (zle 0 (x.VR)) (
  _root_.cond (zle 0 (x.k.U₀)) ( _root_.cond (zle 0 (x.k.S₀)) ( _root_.cond (zle 0 (x.k.K)) ( _root_.cond (zle 1 x.k.L₀) (
  _root_.cond (zle 1 x.k.R₀) ( _root_.cond (zle x.k.c.hi 72351744000) ( _root_.cond (zle x.k.va.lo x.k.va.hi) ( _root_.cond (zle x.k.vb.lo x.k.vb.hi) (
  _root_.cond (zle x.k.va.hi (Int.ofNat (Risk.vz x.cls))) ( _root_.cond (zle x.k.vb.hi (Int.ofNat (Risk.vz x.cls))) ( _root_.cond (zle x.k.U₀ 68719476736) ( _root_.cond (zle x.k.S₀ 68719476736) (
  _root_.cond (zle x.k.Bm 14680064000000000) ( _root_.cond (Nat.blt 0 C.Qb) ( _root_.cond (Nat.blt 0 C.Qd) ( _root_.cond (Nat.ble (Nat.mul (qhB (Nat.shiftRight (Nat.sub C.cx C.m₂) 20)) 2097152000) (Nat.mul (Nat.add C.Bm 2097152000) C.Qd)) (
  true) false) false) false) false) false) false) false) false) false) false) false) false) false) false) false) false) false) false) false) false) false) false) false) false) false) false) false) false) false) false) false) false) false) false) false) false) false) false) false) false
theorem signN_ok {T : BT} {H L : ℕ → RT} {P : ℕ} {x : Env} {C : FN} (hC : C = mkN T H L P x) (h : signN C x = true) :
    FB C x (nt x.k.c.lo) (nt x.k.c.hi) ∧ 0 ≤ x.k.piece.lo ∧ 0 ≤ x.k.K := by
  unfold signN at h
  simp only [cond_iff,zle_iff,blt_iff,ble_iff] at h
  obtain ⟨h_c1,h_c2,h_l1,h_l2,h_r1,h_r2,h_a1,h_a2,h_b1,h_b2,h_p1,h_p2,h_t1,h_bm,h_e,h_q1,h_q2,h_q3,h_el,h_eh,h_wl,h_wh,h_vl,h_vr,h_u0,h_s0,h_kk,h_L0,h_R0,h_c3,h_aa,h_bb,h_av,h_bv,h_u1,h_s1,h_bs,h_pb,h_pd,h_pr,_⟩ := h
  have m₁ : ∀ a : ℤ, 0 ≤ max 8808038400 (a-1048576000)-1048576000 := fun a => by
    have := le_max_left 8808038400 (a-1048576000);omega
  have hv : ((Int.ofNat (Risk.vz x.cls):ℤ)) = (Risk.vz x.cls:ℕ) := rfl
  rw [hv] at h_av h_bv
  refine ⟨?_,h_p1,h_kk⟩
  subst hC
  exact
    { c₁e := (nt_eq h_c1).symm
      c₂e := (nt_eq h_c2).symm
      c₂s := by have := nt_eq h_c2;omega
      ca := rfl
      cr := rfl
      cx := rfl
      cy := rfl
      l₁ := (nt_eq h_l1).symm
      l₂ := (nt_eq h_l2).symm
      r₁ := (nt_eq h_r1).symm
      r₂ := (nt_eq h_r2).symm
      a₁ := (nt_eq h_a1).symm
      a₂ := (nt_eq h_a2).symm
      b₁ := (nt_eq h_b1).symm
      b₂ := (nt_eq h_b2).symm
      a₃ := by have a := nt_eq h_a1;have b := nt_eq h_a2;show nt _ ≤ nt _;omega
      b₃ := by have a := nt_eq h_b1;have b := nt_eq h_b2;show nt _ ≤ nt _;omega
      a₄ := by have b := nt_eq h_a2;show nt _ ≤ _;omega
      b₄ := by have b := nt_eq h_b2;show nt _ ≤ _;omega
      Qa := congrArg qhP (shr _ 20)
      Qb := congrArg qlP (shr _ 20)
      Qc := congrArg qhP (shr _ 20)
      Qd := congrArg qlP (shr _ 20)
      pb := h_pb
      pd := h_pd
      P₁ := (nt_eq h_p1).symm
      P₂ := (nt_eq h_p2).symm
      t₁ := by show ((nt (zs _ _):ℕ):ℤ) = _;rw [zs_eq,nt_eq (by omega)]
      t₂ := by show _ ≤ ((nt (zs _ _):ℕ):ℤ);rw [zs_eq];exact le_nt _
      Bm := (nt_eq h_bm).symm
      sl := by
        show ((nt (zs (mx _ (zs _ _)) _):ℕ):ℤ) = _
        rw [zs_eq,mx_eq,zs_eq,nt_eq (m₁ _)]
      sr := by
        show ((nt (zs (mx _ (zs _ _)) _):ℕ):ℤ) = _
        rw [zs_eq,mx_eq,zs_eq,nt_eq (m₁ _)]
      E := (nt_eq h_e).symm
      q₁ := (nt_eq h_q1).symm
      q₂ := (nt_eq h_q2).symm
      q₃ := (nt_eq h_q3).symm
      j₁ := j1N_eq _
      j₂ := j2N_eq _
      el := (nt_eq h_el).symm
      eh := by show _ = ((nt _+247464:ℕ):ℤ);rw [Nat.cast_add,nt_eq h_eh];rfl
      wl := (nt_eq h_wl).symm
      wh := by show _ = ((nt _+247464:ℕ):ℤ);rw [Nat.cast_add,nt_eq h_wh];rfl
      vL := by show _ = ((84*nt _:ℕ):ℤ);rw [Nat.cast_mul,nt_eq h_vl];rfl
      vR := by show _ = ((84*nt _:ℕ):ℤ);rw [Nat.cast_mul,nt_eq h_vr];rfl
      i₁ := rfl
      w₁ := wO_eq _
      J₁ := jO_eq _
      i₂ := rfl
      w₂ := wO_eq _
      J₂ := jO_eq _
      m₁ := (nt_eq (by omega)).symm
      m₂ := (nt_eq h_u0).symm
      m₃ := (nt_eq (by omega)).symm
      m₄ := (nt_eq h_s0).symm
      n₁ := by have := nt_eq (z:=x.k.L₀) (by omega);show 0 < nt _;omega
      n₃ := by have := nt_eq (z:=x.k.R₀) (by omega);show 0 < nt _;omega
      n₂ := by have := nt_eq h_u0;show nt _ ≤ _;omega
      n₄ := by have := nt_eq h_s0;show nt _ ≤ _;omega
      Bs := by have := nt_eq h_bm;show nt _ ≤ _;omega
      pr := by have h := h_pr;rw [shr] at h;exact h }

/-! ### The two boxes -/
def bO (z : ℤ) : ℕ := nt (Col.za z 68719476736)
def ps (a : IS) : Bool := _root_.cond (zle 0 a.lo) (zle 0 a.hi) false
def psB (Z : IB) : Bool := _root_.cond (ps Z.gap) (_root_.cond (zle (-68719476736) Z.off.lo) (_root_.cond (zle (-68719476736) Z.off.hi) (_root_.cond (ps Z.dl) (_root_.cond (ps Z.dr) (_root_.cond (ps Z.left) (ps Z.right)
  false) false) false) false) false) false
def wnO (Z : IB) : WN := ⟨nt Z.gap.lo,nt Z.gap.hi,bO Z.off.lo,bO Z.off.hi,nt Z.dl.lo,nt Z.dl.hi,nt Z.dr.lo,nt Z.dr.hi,nt Z.left.lo,nt Z.left.hi,nt Z.right.lo,nt Z.right.hi⟩
theorem ps_iff {A : IS} {y : ℝ} (h : ps A = true) : A.re.has y ↔ rn (nt A.lo) ≤ y ∧ y ≤ rn (nt A.hi) := by
  unfold ps at h
  rw [cond_iff,zle_iff,zle_iff] at h
  rw [←rn_rd,←rn_rd,nt_eq h.1,nt_eq h.2]
  exact Iff.rfl
theorem bO_eq {z : ℤ} (h : -68719476736 ≤ z) : rn (bO z) = rd z+32.768 := by
  unfold bO
  rw [←rn_rd,Col.za_eq,nt_eq (by omega),rd_add]
  norm_num [rd]
theorem box_iff {Z : IB} (h : psB Z = true) {y : Cut} : (wnO Z).has y ↔ Z.re.holds y := by
  unfold psB at h
  simp only [cond_iff] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := h
  rw [zle_iff] at h₂ h₃
  have e₁ : Z.re.gap.has y.g ↔ _ := ps_iff h₁
  have e₂ : Z.re.off.has y.e ↔ rn (bO Z.off.lo) ≤ y.e+32.768 ∧ y.e+32.768 ≤ rn (bO Z.off.hi) := by
    rw [bO_eq h₂,bO_eq h₃,add_le_add_iff_right,add_le_add_iff_right];exact Iff.rfl
  have e₃ : Z.re.dl.has y.dl ↔ _ := ps_iff h₄
  have e₄ : Z.re.dr.has y.dr ↔ _ := ps_iff h₅
  have e₅ : Z.re.left.has y.L ↔ _ := ps_iff h₆
  have e₆ : Z.re.right.has y.R ↔ _ := ps_iff h₇
  constructor
  · intro h
    exact ⟨e₁.mpr ⟨h.g₁,h.g₂⟩,e₂.mpr ⟨h.o₁,h.o₂⟩,e₃.mpr ⟨h.d₁,h.d₂⟩,e₄.mpr ⟨h.e₁,h.e₂⟩,e₅.mpr ⟨h.L₁,h.L₂⟩,e₆.mpr ⟨h.R₁,h.R₂⟩⟩
  intro ⟨k₁,k₂,k₃,k₄,k₅,k₆⟩
  have k₁ := e₁.mp k₁
  have k₂ := e₂.mp k₂
  have k₃ := e₃.mp k₃
  have k₄ := e₄.mp k₄
  have k₅ := e₅.mp k₅
  have k₆ := e₆.mp k₆
  exact ⟨k₁.1,k₁.2,k₂.1,k₂.2,k₃.1,k₃.2,k₄.1,k₄.2,k₅.1,k₅.2,k₆.1,k₆.2⟩

/-! ### Rows: every row of `t` lies in `Z`, and its part in `W` lies in the row of `t'` -/
/-- `l i ≤ a i` for the digits of `a = min (g,w)` and `l = k`, upper ends by complement. -/
def clipT (c c' r n wl wh : ℕ) : Bool := seqN (Nat.mul 6 n) fun K => seqN (msk K) fun M => seqN (grd K) fun g => seqN (rep 432 n) fun R =>
  seqN (Nat.shiftRight c (Nat.mul 432 r)) fun X => seqN (Nat.shiftRight c' (Nat.mul 432 r)) fun Y =>
    _root_.cond (geT (Nat.land X M) (Nat.mul wl R) (Nat.land Y M) g)
      (geT (Nat.sub M (Nat.land (Nat.shiftRight X 36) M)) (Nat.sub M (Nat.mul wh R)) (Nat.sub M (Nat.land (Nat.shiftRight Y 36) M)) g) false
theorem V_sub {a b : ℕ → ℕ} : ∀ {K : ℕ}, (∀ i, b i ≤ a i) → V a K-V b K = V (fun i => a i-b i) K
  | 0,_ => rfl
  | K+1,h => by
    have ih := V_sub (K:=K) fun i => h (i+1)
    have m := Red.V_le (K:=K) fun i => h (i+1)
    have h₀ := h 0
    change a 0+4722366482869645213696*V (fun i => a (i+1)) K-(b 0+4722366482869645213696*V (fun i => b (i+1)) K) =
      a 0-b 0+4722366482869645213696*V (fun i => a (i+1)-b (i+1)) K
    omega
theorem msk_V (K : ℕ) : msk K = V (Red.cst 68719476735) K := (Red.V_cst _ _).symm
theorem lo_f {a b c : ℕ} {z : ℤ} (h : b ≤ a ∨ b ≤ c) (hc : (c:ℤ) = z+34359738368) : (b:ℤ)-34359738368 ≤ max ((a:ℤ)-34359738368) z := by omega
theorem hi_f {a b c : ℕ} {z : ℤ} (h : a ≤ b ∨ c ≤ b) (hc : (c:ℤ) = z+34359738368) : min ((a:ℤ)-34359738368) z ≤ (b:ℤ)-34359738368 := by omega
theorem clipT_ok {c c' r n : ℕ} {W : IB} (hW : okB W = true) (h : clipT c c' r n (pkL W) (pkH W) = true) {i : ℕ} (hi : i < n) :
    ((rowOf (slot 432 c (r+i))).clip W).sub (rowOf (slot 432 c' (r+i))) = true := by
  unfold okB inRI at hW
  simp only [cond_iff] at hW
  obtain ⟨⟨a₁,a₂⟩,⟨a₃,a₄⟩,⟨a₅,a₆⟩,⟨a₇,a₈⟩,⟨b₁,b₂⟩,b₃,b₄⟩ := hW
  replace a₁ := inR_ok a₁
  replace a₂ := inR_ok a₂
  replace a₃ := inR_ok a₃
  replace a₄ := inR_ok a₄
  replace a₅ := inR_ok a₅
  replace a₆ := inR_ok a₆
  replace a₇ := inR_ok a₇
  replace a₈ := inR_ok a₈
  replace b₁ := inR_ok b₁
  replace b₂ := inR_ok b₂
  replace b₃ := inR_ok b₃
  replace b₄ := inR_ok b₄
  unfold clipT at h
  simp only [seqN_eq,cond_iff] at h
  obtain ⟨h₁,h₂⟩ := h
  have K₀ : ∀ j < 6, 6*i+j < 6*n := by intro j hj;omega
  unfold pkL at h₁
  unfold pkH at h₂
  rw [msk_eq,msk_eq,←per_six,←V_rep (per_add _ _ _ _ _ _)] at h₁
  rw [msk_eq,msk_eq,←per_six,←V_rep (per_add _ _ _ _ _ _),msk_V] at h₂
  have q : ∀ X i, Red.fd X i ≤ Red.cst 68719476735 i := fun X i => Nat.le_of_lt_succ (Red.fd_lt X i)
  have q' := per_le (m:=68719476735) (a:=bz W.gap.hi) (b:=bz W.off.hi) (c:=bz W.dl.hi) (d:=bz W.dr.hi) (e:=bz W.left.hi) (f:=bz W.right.hi)
    ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩
  simp only [Nat.sub_eq,show 6*n = Nat.mul 6 n from rfl] at h₂
  rw [V_sub (q _),V_sub (q _),V_sub (a:=Red.cst 68719476735) q'] at h₂
  have g₁ := geT_ok (Red.fd_lt _) (fun i => Nat.lt_succ_of_le (per_le (m:=68719476735) ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩ i))
    (fun i => (Red.fd_lt _ i).le) h₁
  have g₂ := geT_ok (fun i => Nat.lt_succ_of_le (Nat.sub_le _ _)) (fun i => Nat.lt_succ_of_le (Nat.sub_le _ _)) (fun i => (Nat.sub_le _ _).trans (by unfold Red.cst;norm_num)) h₂
  have p (a b c d e f j : ℕ) (hj : j < 6) : per a b c d e f (6*i+j) = per a b c d e f j := by
    unfold per;rw [Nat.mul_add_mod]
  have l (j : ℕ) (hj : j < 6) := g₁ _ (K₀ j hj)
  have u (j : ℕ) (hj : j < 6) := g₂ _ (K₀ j hj)
  have l' (j : ℕ) (hj : j < 6) := (p _ _ _ _ _ _ j hj) ▸ (fd_field c r i j hj).1 ▸ (fd_field c' r i j hj).1 ▸ l j hj
  have u' (j : ℕ) (hj : j < 6) : slot 36 (slot 432 c (r+i)) (2*j+1) ≤ slot 36 (slot 432 c' (r+i)) (2*j+1) ∨
      per (bz W.gap.hi) (bz W.off.hi) (bz W.dl.hi) (bz W.dr.hi) (bz W.left.hi) (bz W.right.hi) j ≤ slot 36 (slot 432 c' (r+i)) (2*j+1) := by
    have k := u j hj
    have k₁ := q (Nat.shiftRight (Nat.shiftRight c (Nat.mul 432 r)) 36) (6*i+j)
    have k₂ := q (Nat.shiftRight (Nat.shiftRight c' (Nat.mul 432 r)) 36) (6*i+j)
    have k₃ := q' (6*i+j)
    rw [(fd_field c r i j hj).2,(fd_field c' r i j hj).2,p _ _ _ _ _ _ j hj] at k
    rw [(fd_field c r i j hj).2] at k₁
    rw [(fd_field c' r i j hj).2] at k₂
    rw [p _ _ _ _ _ _ j hj] at k₃
    simp only [Red.cst] at k k₁ k₂ k₃
    omega
  have l₀ : slot 36 (slot 432 c' (r+i)) 0 ≤ slot 36 (slot 432 c (r+i)) 0 ∨ slot 36 (slot 432 c' (r+i)) 0 ≤ bz W.gap.lo := l' 0 (by norm_num)
  have l₁ : slot 36 (slot 432 c' (r+i)) 2 ≤ slot 36 (slot 432 c (r+i)) 2 ∨ slot 36 (slot 432 c' (r+i)) 2 ≤ bz W.off.lo := l' 1 (by norm_num)
  have l₂ : slot 36 (slot 432 c' (r+i)) 4 ≤ slot 36 (slot 432 c (r+i)) 4 ∨ slot 36 (slot 432 c' (r+i)) 4 ≤ bz W.dl.lo := l' 2 (by norm_num)
  have l₃ : slot 36 (slot 432 c' (r+i)) 6 ≤ slot 36 (slot 432 c (r+i)) 6 ∨ slot 36 (slot 432 c' (r+i)) 6 ≤ bz W.dr.lo := l' 3 (by norm_num)
  have l₄ : slot 36 (slot 432 c' (r+i)) 8 ≤ slot 36 (slot 432 c (r+i)) 8 ∨ slot 36 (slot 432 c' (r+i)) 8 ≤ bz W.left.lo := l' 4 (by norm_num)
  have l₅ : slot 36 (slot 432 c' (r+i)) 10 ≤ slot 36 (slot 432 c (r+i)) 10 ∨ slot 36 (slot 432 c' (r+i)) 10 ≤ bz W.right.lo := l' 5 (by norm_num)
  have u₀ : slot 36 (slot 432 c (r+i)) 1 ≤ slot 36 (slot 432 c' (r+i)) 1 ∨ bz W.gap.hi ≤ slot 36 (slot 432 c' (r+i)) 1 := u' 0 (by norm_num)
  have u₁ : slot 36 (slot 432 c (r+i)) 3 ≤ slot 36 (slot 432 c' (r+i)) 3 ∨ bz W.off.hi ≤ slot 36 (slot 432 c' (r+i)) 3 := u' 1 (by norm_num)
  have u₂ : slot 36 (slot 432 c (r+i)) 5 ≤ slot 36 (slot 432 c' (r+i)) 5 ∨ bz W.dl.hi ≤ slot 36 (slot 432 c' (r+i)) 5 := u' 2 (by norm_num)
  have u₃ : slot 36 (slot 432 c (r+i)) 7 ≤ slot 36 (slot 432 c' (r+i)) 7 ∨ bz W.dr.hi ≤ slot 36 (slot 432 c' (r+i)) 7 := u' 3 (by norm_num)
  have u₄ : slot 36 (slot 432 c (r+i)) 9 ≤ slot 36 (slot 432 c' (r+i)) 9 ∨ bz W.left.hi ≤ slot 36 (slot 432 c' (r+i)) 9 := u' 4 (by norm_num)
  have u₅ : slot 36 (slot 432 c (r+i)) 11 ≤ slot 36 (slot 432 c' (r+i)) 11 ∨ bz W.right.hi ≤ slot 36 (slot 432 c' (r+i)) 11 := u' 5 (by norm_num)
  clear l u l' u' g₁ g₂ h₁ h₂ q q' p K₀
  generalize slot 432 c (r+i) = v at *
  generalize slot 432 c' (r+i) = v' at *
  unfold IB.sub IB.clip IS.sub IS.clip rowOf
  simp only [Bool.and_eq_true,decide_eq_true_eq,field_eq]
  exact ⟨⟨lo_f l₀ a₁.1,hi_f u₀ a₂.1⟩,⟨lo_f l₁ a₃.1,hi_f u₁ a₄.1⟩,⟨lo_f l₂ a₅.1,hi_f u₂ a₆.1⟩,⟨lo_f l₃ a₇.1,hi_f u₃ a₈.1⟩,⟨lo_f l₄ b₁.1,hi_f u₄ b₂.1⟩,lo_f l₅ b₃.1,hi_f u₅ b₄.1⟩

theorem piece_len (i n : ℕ) : (_root_.cond (Nat.ble n (Nat.sub 60 (Nat.mod i 60))) n (Nat.sub 60 (Nat.mod i 60))) ≤ 60-i%60 ∧
    (_root_.cond (Nat.ble n (Nat.sub 60 (Nat.mod i 60))) n (Nat.sub 60 (Nat.mod i 60))) ≤ n := by
  change (_root_.cond (Nat.ble n (60-i%60)) n (60-i%60)) ≤ 60-i%60 ∧ (_root_.cond (Nat.ble n (60-i%60)) n (60-i%60)) ≤ n
  cases hh : Nat.ble n (60-i%60)
  · have : ¬ n ≤ 60-i%60 := fun h' => by rw [Nat.ble_eq_true_of_le h'] at hh;exact Bool.noConfusion hh
    exact ⟨le_rfl,by change 60-i%60 ≤ n;omega⟩
  exact ⟨Nat.le_of_ble_eq_true hh,le_rfl⟩
/-- A test of pairs of rows, chunk by chunk. -/
def walk (t t' : Tree) (f : ℕ → ℕ → ℕ → ℕ → Bool) (fuel : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ n => Nat.beq n 0) (fun _ ih i n => _root_.cond (Nat.beq n 0) true
    (seqN (Nat.div i 60) fun q => seqN (Nat.mod i 60) fun r => seqN (Nat.sub 60 r) fun s => seqN (_root_.cond (Nat.ble n s) n s) fun k =>
      _root_.cond (f (getF t q) (getF t' q) r k) (seqN (Nat.add i k) fun i => seqN (Nat.sub n k) fun n => ih i n) false)) fuel
theorem walk_ok {t t' : Tree} {f : ℕ → ℕ → ℕ → ℕ → Bool} {Q : IB → IB → Prop}
    (hf : ∀ c c' r k, f c c' r k = true → ∀ i < k, Q (rowOf (slot 432 c (r+i))) (rowOf (slot 432 c' (r+i)))) :
    ∀ {m i n : ℕ}, walk t t' f m i n = true → ∀ j, i ≤ j → j < i+n → Q (bookOf t j) (bookOf t' j)
  | 0,i,n,h,j,h₁,h₂ => by
    have : n = 0 := Nat.eq_of_beq_eq_true h
    omega
  | m+1,i,n,h,j,h₁,h₂ => by
    change _root_.cond (Nat.beq n 0) true (seqN (Nat.div i 60) fun q => seqN (Nat.mod i 60) fun r => seqN (Nat.sub 60 r) fun s =>
      seqN (_root_.cond (Nat.ble n s) n s) fun k => _root_.cond (f (getF t q) (getF t' q) r k)
        (seqN (Nat.add i k) fun i => seqN (Nat.sub n k) fun n => walk t t' f m i n) false) = true at h
    cases hn : Nat.beq n 0 with
    | true =>
      have : n = 0 := Nat.eq_of_beq_eq_true hn
      omega
    | false =>
      rw [hn] at h
      simp only [seqN_eq,Bool.cond_false,cond_iff,getF_eq] at h
      obtain ⟨h₃,h₄⟩ := h
      have hk := piece_len i n
      generalize _root_.cond (Nat.ble n (Nat.sub 60 (Nat.mod i 60))) n (Nat.sub 60 (Nat.mod i 60)) = k at *
      rcases lt_or_ge j (i+k) with hj|hj
      · have e₁ : j/60 = i/60 := by omega
        have e₂ : j%60 = i%60+(j-i) := by omega
        unfold bookOf
        rw [e₁,e₂]
        exact hf _ _ _ _ h₃ (j-i) (by omega)
      exact walk_ok hf h₄ j hj (by change j < i+k+(n-k);omega)
/-- The rows `j,…,j+w-1` of a group. -/
def rowsN (t t' : Tree) (Z W : IB) (j w : ℕ) : Bool := _root_.cond (okB Z) (_root_.cond (okB W) (seqN (pkL Z) fun zl => seqN (pkH Z) fun zh => seqN (pkL W) fun wl => seqN (pkH W) fun wh =>
  walk t t' (fun c c' r k => _root_.cond (chunkT c r k zl zh) (clipT c c' r k wl wh) false) 60 j w) false) false
theorem done_sub {Z W : IB} (h : Z.sub W = true) : Z.done W = true := by unfold IB.done;rw [h,Bool.or_true]
theorem rowsN_ok {t t' : Tree} {Z W : IB} {j w : ℕ} (h : rowsN t t' Z W j w = true) : ∀ i, j ≤ i → i < j+w →
    (bookOf t i).done Z = true ∧ ((bookOf t i).clip W).done (bookOf t' i) = true := by
  unfold rowsN at h
  simp only [cond_iff,seqN_eq] at h
  obtain ⟨h₁,h₂,h⟩ := h
  refine walk_ok (Q:=fun a b => a.done Z = true ∧ (a.clip W).done b = true) ?_ h
  intro c c' r k h i hi
  rw [cond_iff] at h
  exact ⟨done_sub (chunkT_ok h₁ h.1 hi),done_sub (clipT_ok h₂ h.2 hi)⟩
/-- Rows that do not change. -/
def sameT (c c' r k : ℕ) : Bool := _root_.cond (Nat.beq c c') true (Nat.beq (Nat.mod (Nat.shiftRight c (Nat.mul 432 r)) (Nat.pow 2 (Nat.mul 432 k)))
  (Nat.mod (Nat.shiftRight c' (Nat.mul 432 r)) (Nat.pow 2 (Nat.mul 432 k))))
theorem slot_cut (c r k i : ℕ) (hi : i < k) : slot 432 c (r+i) = c/2^(432*r)%2^(432*k)/2^(432*i)%2^432 := by
  unfold slot
  rw [Nat.shiftRight_eq_div_pow]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,Nat.testBit_div_two_pow,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]
  by_cases hj : j < 432
  · have : j+432*i < 432*k := by
      have := Nat.mul_le_mul_left 432 (Nat.succ_le_of_lt hi)
      omega
    simp only [hj,this,decide_true,Bool.true_and]
    congr 1
    ring
  simp [hj]
theorem sameT_ok {c c' r k : ℕ} (h : sameT c c' r k = true) (i : ℕ) (hi : i < k) : slot 432 c (r+i) = slot 432 c' (r+i) := by
  unfold sameT at h
  cases h₁ : Nat.beq c c' with
  | true => rw [Nat.eq_of_beq_eq_true h₁]
  | false =>
    rw [h₁] at h
    have h₂ := Nat.eq_of_beq_eq_true h
    rw [shr,shr] at h₂
    have h₃ : c/2^(432*r)%2^(432*k) = c'/2^(432*r)%2^(432*k) := h₂
    rw [slot_cut c r k i hi,slot_cut c' r k i hi,h₃]
theorem sub_refl (Z : IB) : Z.sub Z = true := by
  unfold IB.sub IS.sub
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  omega
/-- The rows outside the groups `l` (first row and length, in increasing order) from row `i` on. -/
def restN (t t' : Tree) (l : List (ℕ × ℕ)) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun i => walk t t' sameT 60 i (Nat.sub 2760 i))
    (fun g _ ih i => _root_.cond (Nat.ble i g.1) (_root_.cond (walk t t' sameT 60 i (Nat.sub g.1 i)) (seqN (Nat.add g.1 g.2) fun i => ih i) false) false) l
def AllG (Q : ℕ → ℕ → Prop) : List (ℕ × ℕ) → Prop
  | [] => True
  | g::l => Q g.1 g.2 ∧ AllG Q l
/-- What a tested group says. -/
def Rows (t t' : Tree) (j w : ℕ) : Prop := ∀ i, j ≤ i → i < j+w → RowOk (bookOf t) (bookOf t') i
theorem rest_same {t t' : Tree} {i n : ℕ} (h : walk t t' sameT 60 i n = true) (k : ℕ) (h₁ : i ≤ k) (h₂ : k < i+n) : RowOk (bookOf t) (bookOf t') k :=
  row_same (done_sub ((walk_ok (Q:=fun a b => a.sub b = true) (fun c c' r k h i hi => by rw [sameT_ok h i hi];exact sub_refl _) h) k h₁ h₂))
theorem rest_ok {t t' : Tree} : ∀ {l : List (ℕ × ℕ)} {i : ℕ}, restN t t' l i = true → AllG (Rows t t') l → ∀ k, i ≤ k → k < 2760 → RowOk (bookOf t) (bookOf t') k
  | [],i,h,_,k,h₁,h₂ => rest_same h k h₁ (by change k < i+(2760-i);omega)
  | g::l,i,h,ha,k,h₁,h₂ => by
    change _root_.cond (Nat.ble i g.1) (_root_.cond (walk t t' sameT 60 i (Nat.sub g.1 i)) (seqN (Nat.add g.1 g.2) fun i => restN t t' l i) false) false = true at h
    simp only [cond_iff,ble_iff,seqN_eq] at h
    obtain ⟨e₁,e₂,e₃⟩ := h
    rcases lt_or_ge k g.1 with h₃|h₃
    · exact rest_same e₂ k h₁ (by change k < i+(g.1-i);omega)
    rcases lt_or_ge k (g.1+g.2) with h₄|h₄
    · exact ha.1 k h₃ h₄
    exact rest_ok e₃ ha.2 k h₄ h₂
/-- One stage of the run. -/
theorem stage_new {t t' : Tree} {l : List (ℕ × ℕ)} (hl : AllG (Rows t t') l) (h : restN t t' l 0 = true) (hG : Actual (hit (real (bookOf t)))) :
    Actual (hit (real (bookOf t'))) := stage_ok (fun i hi => rest_ok h hl i (Nat.zero_le _) hi) hG

/-! ### The group -/
/-- One source interval with its plan `P` of depth `n`. -/
structure Pc where
  x : Env
  P : ℕ
  n : ℕ
def rootW (C : FN) (W : WN) (n : ℕ) (Z : WN) : Bool := root C W n Z.g₁ Z.g₂ Z.o₁ Z.o₂ Z.d₁ Z.d₂ Z.e₁ Z.e₂ Z.L₁ Z.L₂ Z.R₁ Z.R₂
def pcN (B : Box) (T : BT) (H L : ℕ → RT) (t : Tree) (Z W : IB) (g : Pc) : Bool :=
  _root_.cond (ctxN B t Z g.x) (_root_.cond (signN (mkN T H L g.P g.x) g.x) (rootW (mkN T H L g.P g.x) (wnO W) g.n (wnO Z)) false) false
/-- The intervals cover the rows. -/
def chain (hi : ℤ) (l : List Pc) : ℤ → Bool := List.rec (motive := fun _ => ℤ → Bool) (fun _ => false)
  (fun g _ ih lo => _root_.cond (zle g.x.k.c.lo lo) (_root_.cond (zle hi g.x.k.c.hi) true (ih g.x.k.c.hi)) false) l
theorem chain_ok {hi : ℤ} {p : ℝ} (hp : p ≤ rd hi) : ∀ {l : List Pc} {lo : ℤ}, chain hi l lo = true → rd lo ≤ p → ∃ g ∈ l, g.x.k.c.re.has p
  | [],_,h,_ => Bool.noConfusion h
  | g::l,lo,h,h₁ => by
    change _root_.cond (zle g.x.k.c.lo lo) (_root_.cond (zle hi g.x.k.c.hi) true (chain hi l g.x.k.c.hi)) false = true at h
    rw [cond_iff,zle_iff] at h
    have h₀ := (rd_mono h.1).trans h₁
    cases hh : zle hi g.x.k.c.hi with
    | true => exact ⟨g,List.mem_cons_self,⟨h₀,hp.trans (rd_mono (zle_iff.mp hh))⟩⟩
    | false =>
      rw [hh] at h
      rcases le_total p (rd g.x.k.c.hi) with h₂|h₂
      · exact ⟨g,List.mem_cons_self,⟨h₀,h₂⟩⟩
      obtain ⟨g',h₃,h₄⟩ := chain_ok hp h.2 h₂
      exact ⟨g',List.mem_cons_of_mem _ h₃,h₄⟩
def grpN (B : Box) (T : BT) (H L : ℕ → RT) (t t' : Tree) (Z W : IB) (j w : ℕ) (l : List Pc) : Bool :=
  _root_.cond (rowsN t t' Z W j w) (_root_.cond (psB Z) (_root_.cond (psB W) (_root_.cond (chain (26214400*(j+w)) l (26214400*j)) (l.all (pcN B T H L t Z W)) false) false) false) false
theorem rd_cell (n : ℕ) : rd (26214400*n) = (n:ℝ)/80 := by unfold rd;push_cast;ring
theorem grpN_ok {B : Box} {T : BT} {H L : ℕ → RT} (ok : B.OK) (hT : T.Good) (rk : (Red.risks H L).OK) {t t' : Tree} {Z W : IB} {j w : ℕ} {l : List Pc}
    (h : grpN B T H L t t' Z W j w l = true) : Rows t t' j w := by
  intro i g₁ g₂ TT ht a p q hw ha hp hq hn hm hG hs hz
  unfold grpN at h
  simp only [cond_iff,List.all_eq_true] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h
  obtain ⟨k₁,k₂⟩ := rowsN_ok h₁ i g₁ g₂
  have s : Spot (real (bookOf t)) TT a p q := ⟨ht,hw,ha,hp,hq,hn,hm,hG⟩
  have hZ := IB.done_ok k₁ hz
  refine IB.done_ok k₂ (IB.clip_ok hz ?_)
  have c₁ : (i:ℝ)/80 ≤ p := hs.1
  have d₁ : (j:ℝ) ≤ i := by exact_mod_cast g₁
  have c₂ : p ≤ ((i:ℝ)+1)/80 := hs.2
  have d₂ : (i:ℝ)+1 ≤ j+w := by exact_mod_cast g₂
  obtain ⟨g,hg,hp'⟩ : ∃ g ∈ l, g.x.k.c.re.has p := chain_ok (by unfold rd;push_cast;linarith only [c₂,d₂]) h₄ (by rw [rd_cell];linarith only [c₁,d₁])
  have k := h₅ g hg
  unfold pcN at k
  simp only [cond_iff] at k
  obtain ⟨e₁,e₂,e₃⟩ := k
  have v := ctx_ok ok s hZ (ctxN_ok e₁)
  obtain ⟨f,f₁,f₂⟩ := signN_ok rfl e₂
  obtain ⟨κ,hκ⟩ := tail_ok
  obtain ⟨kn,sd⟩ := v.real hp'
  have S : Sit' (mkN T H L g.P g.x) g.x _ _ κ H L s :=
    { f := f
      t := hκ
      T := hT
      num := v.num
      kn := kn
      pc := f₁
      K := rd_nonneg f₂
      rk := rk
      hH := rfl
      hL := rfl
      sd := ⟨sd.west,sd.east⟩
      vl := fun z a p hz hp ha hl => (v.tie.left_hi z a p hz hp ha hl).2
      vr := fun z p q hz hp hq hr => (v.tie.right_hi z p q hz hp hq hr).2 }
  exact (box_iff h₃).mp (root_ok S ((box_iff h₂).mpr hZ) e₃)
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Fast
