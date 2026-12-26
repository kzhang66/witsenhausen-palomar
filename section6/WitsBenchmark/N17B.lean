/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.N17A

@[expose] public section

/-! Fast E.17: what the numbers of an interval mean, the states, and one-sided force bounds. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Fast
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Wits.Gaussian.V14.Staircase.Central77
open Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
open Col (seqN seqN_eq BT colV claim)
open Red (find find_at pick_in split_e colI blt_iff ble_iff dn_nat up_nat dn_mono_nn dn_mono_np up_neg)
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-- The numbers of `C` belong to the interval `x`, whose ends are `c₁` and `c₂`. -/
structure FB (C : FN) (x : Env) (c₁ c₂ : ℕ) : Prop where
  c₁e : x.k.c.lo = (c₁:ℤ)
  c₂e : x.k.c.hi = (c₂:ℤ)
  c₂s : c₂ ≤ 72351744000
  ca : C.ca = c₁+137440002047
  cr : C.cr = c₁
  cx : C.cx = c₂+137438953472
  cy : C.cy = c₂+1048575
  l₁ : x.k.l.lo = (C.l₁:ℤ)
  l₂ : x.k.l.hi = (C.l₂:ℤ)
  r₁ : x.k.r.lo = (C.r₁:ℤ)
  r₂ : x.k.r.hi = (C.r₂:ℤ)
  a₁ : x.k.va.lo = (C.a₁:ℤ)
  a₂ : x.k.va.hi = (C.a₂:ℤ)
  b₁ : x.k.vb.lo = (C.b₁:ℤ)
  b₂ : x.k.vb.hi = (C.b₂:ℤ)
  a₃ : C.a₁ ≤ C.a₂
  b₃ : C.b₁ ≤ C.b₂
  a₄ : C.a₂ ≤ Risk.vz x.cls
  b₄ : C.b₂ ≤ Risk.vz x.cls
  Qa : C.Qa = qhP (c₁/1048576)
  Qb : C.Qb = qlP ((c₁+1048575)/1048576)
  Qc : C.Qc = qhP (c₂/1048576)
  Qd : C.Qd = qlP ((c₂+1048575)/1048576)
  pb : 0 < C.Qb
  pd : 0 < C.Qd
  P₁ : x.k.piece.lo = (C.P₁:ℤ)
  P₂ : x.k.piece.hi = (C.P₂:ℤ)
  t₁ : (C.t₁:ℤ) = 68719476736-x.k.tau.hi
  t₂ : 68719476736-x.k.tau.lo ≤ (C.t₂:ℤ)
  Bm : x.k.Bm = (C.Bm:ℤ)
  sl : (C.sl:ℤ) = max 8808038400 (x.k.gl-1048576000)-1048576000
  sr : (C.sr:ℤ) = max 8808038400 (x.k.gr-1048576000)-1048576000
  E : x.k.E = (C.E:ℤ)
  q₁ : x.k.q₁ = (C.q₁:ℤ)
  q₂ : x.k.q₂ = (C.q₂:ℤ)
  q₃ : x.k.q₃ = (C.q₃:ℤ)
  j₁ : (C.j₁:ℤ) = if 32505856000 ≤ x.k.c.lo then 9646899200 else 8808038400
  j₂ : (C.j₂:ℤ) = if 13526630400 ≤ x.k.c.lo then 1279262720 else 2097152000
  el : x.east.lo = (C.el:ℤ)
  eh : x.east.hi+247464 = (C.eh:ℤ)
  wl : x.west.lo = (C.wl:ℤ)
  wh : x.west.hi+247464 = (C.wh:ℤ)
  vL : 84*x.VL = (C.vL:ℤ)
  vR : 84*x.VR = (C.vR:ℤ)
  i₁ : C.i₁ = c₁/5242880
  w₁ : C.w₁ = Src.wt (c₁/5242880)
  J₁ : C.J₁ = Src.jt (c₁/5242880)
  i₂ : C.i₂ = (c₂+5242879)/5242880
  w₂ : C.w₂ = Src.wt ((c₂+5242879)/5242880)
  J₂ : C.J₂ = Src.jt ((c₂+5242879)/5242880)
  m₁ : x.k.L₀ = (C.m₁:ℤ)
  m₂ : x.k.U₀ = (C.m₂:ℤ)
  m₃ : x.k.R₀ = (C.m₃:ℤ)
  m₄ : x.k.S₀ = (C.m₄:ℤ)
  n₁ : 0 < C.m₁
  n₃ : 0 < C.m₃
  n₂ : C.m₂ ≤ 68719476736
  n₄ : C.m₄ ≤ 68719476736
  Bs : C.Bm ≤ 14680064000000000
  pr : qhB ((C.cx-C.m₂)/1048576)*2097152000 ≤ (C.Bm+2097152000)*C.Qd

/-- The actual cut lies in the box; the offset has the bias `2^36`. -/
structure Hs (x : Cut) (g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂ : ℕ) : Prop where
  g₁ : rn g₁ ≤ x.g
  g₂ : x.g ≤ rn g₂
  o₁ : rn o₁ ≤ x.e+32.768
  o₂ : x.e+32.768 ≤ rn o₂
  d₁ : rn d₁ ≤ x.dl
  d₂ : x.dl ≤ rn d₂
  e₁ : rn e₁ ≤ x.dr
  e₂ : x.dr ≤ rn e₂
  L₁ : rn L₁ ≤ x.L
  L₂ : x.L ≤ rn L₂
  R₁ : rn R₁ ≤ x.R
  R₂ : x.R ≤ rn R₂
/-- The box lies in the widths of the interval. -/
structure Iv (C : FN) (g₁ L₁ L₂ R₁ R₂ : ℕ) : Prop where
  g : 8808038400 ≤ g₁
  l₁ : C.m₁ ≤ L₁
  l₂ : L₂ ≤ C.m₂
  r₁ : C.m₃ ≤ R₁
  r₂ : R₂ ≤ C.m₄

variable {G : Book} {TT : ℝ → ℝ} {a p q κ : ℝ} {C : FN} {x : Env} {c₁ c₂ : ℕ}

/-! ### Columns -/
theorem fd_lt (v j : ℕ) : fd v j < 281474976710656 := by
  unfold fd
  exact lt_of_le_of_lt Nat.and_le_right (by norm_num)
theorem claim_fd (v j : ℕ) : claim v j = (fd v j:ℤ)-140737488355328 := by
  unfold claim fd
  rw [Col.zd_eq,Int.subNatNat_eq_coe]
  rfl
theorem term_lo {a₁ a₂ : ℕ} (h : a₁ ≤ a₂) (x : ℕ) :
    ((a₁*(x-140737488355328)/2097152000:ℕ):ℤ)-(((a₂*(140737488355328-x)+2097151999)/2097152000:ℕ):ℤ) =
      min (dn a₁ ((x:ℤ)-140737488355328)) (dn a₂ ((x:ℤ)-140737488355328)) := by
  have h' : (a₁:ℤ) ≤ a₂ := by exact_mod_cast h
  rcases le_total 140737488355328 x with hx|hx
  · have e : (x:ℤ)-140737488355328 = ((x-140737488355328:ℕ):ℤ) := by omega
    rw [e,min_eq_left (dn_mono_nn h' (Int.natCast_nonneg _)),dn_nat,Nat.sub_eq_zero_of_le hx,
      Nat.mul_zero,Nat.zero_add,Nat.div_eq_of_lt (show 2097151999 < 2097152000 by decide),Nat.cast_zero,sub_zero]
  have e : (x:ℤ)-140737488355328 = -((140737488355328-x:ℕ):ℤ) := by omega
  rw [e,min_eq_right (dn_mono_np h' (by simp)),Nat.sub_eq_zero_of_le hx,←up_nat,up_neg]
  norm_num
theorem term_hi {a₁ a₂ : ℕ} (h : a₁ ≤ a₂) (x : ℕ) :
    max (up a₁ ((x:ℤ)-140737488355328)) (up a₂ ((x:ℤ)-140737488355328)) =
    (((a₂*(x-140737488355328)+2097151999)/2097152000:ℕ):ℤ)-((a₁*(140737488355328-x)/2097152000:ℕ):ℤ) := by
  have h' : (a₁:ℤ) ≤ a₂ := by exact_mod_cast h
  rcases le_total 140737488355328 x with hx|hx
  · have e : (x:ℤ)-140737488355328 = ((x-140737488355328:ℕ):ℤ) := by omega
    rw [e,max_eq_right (by rw [up_neg,up_neg];exact neg_le_neg (dn_mono_np h' (neg_nonpos.mpr (Int.natCast_nonneg _)))),up_nat,Nat.sub_eq_zero_of_le hx,
      Nat.mul_zero,Nat.zero_div,Nat.cast_zero,sub_zero]
  have e : (x:ℤ)-140737488355328 = -((140737488355328-x:ℕ):ℤ) := by omega
  rw [e,up_neg,up_neg,neg_neg,max_eq_left (neg_le_neg (dn_mono_nn h' (Int.natCast_nonneg _))),dn_nat,Nat.sub_eq_zero_of_le hx]
  norm_num
theorem cost_ge (x : ℕ) : cup (4*((x:ℤ)-140737488355328)) 10000 ≤ (((4*(x-140737488355328)+9999)/10000:ℕ):ℤ) := by
  unfold cup;omega
theorem part_le {a x : ℕ} (h : a ≤ 2097152000) : (a*(140737488355328-x)+2097151999)/2097152000 ≤ 140737488355328 := by
  have h₁ : a*(140737488355328-x) ≤ 2097152000*140737488355328 := Nat.mul_le_mul h (Nat.sub_le _ _)
  omega
theorem fl₁_le (h : C.a₁ ≤ C.a₂) (h' : C.b₁ ≤ C.b₂) (ha : C.a₂ ≤ 2097152000) (hb : C.b₂ ≤ 2097152000) (v : ℕ) :
    ((fl₁ C v:ℕ):ℤ) ≤ 9223372036854775808000+(colI v).floor ⟨C.a₁,C.a₂⟩ ⟨C.b₁,C.b₂⟩ := by
  unfold fl₁ fl₂ IC.floor colI
  simp only [claim_fd,←term_lo h,←term_lo h']
  have := cost_ge (fd v 6)
  have h₁ := part_le (x:=fd v 2) ha
  have h₂ := part_le (x:=fd v 4) hb
  have h₃ := fd_lt v 6
  change (((9223372036854775808000+fd v 0+C.a₁*(fd v 2-140737488355328)/2097152000+C.b₁*(fd v 4-140737488355328)/2097152000-
    (140737488355328+(C.a₂*(140737488355328-fd v 2)+2097151999)/2097152000+(C.b₂*(140737488355328-fd v 4)+2097151999)/2097152000+
      (4*(fd v 6-140737488355328)+9999)/10000):ℕ)):ℤ) ≤ _
  generalize C.a₁*(fd v 2-140737488355328)/2097152000 = y₁ at *
  generalize C.b₁*(fd v 4-140737488355328)/2097152000 = y₂ at *
  generalize (C.a₂*(140737488355328-fd v 2)+2097151999)/2097152000 = y₃ at *
  generalize (C.b₂*(140737488355328-fd v 4)+2097151999)/2097152000 = y₄ at *
  omega
theorem ro₁_ge (h : C.a₁ ≤ C.a₂) (h' : C.b₁ ≤ C.b₂) (v : ℕ) :
    9223372036854775808000+(colI v).roof ⟨C.a₁,C.a₂⟩ ⟨C.b₁,C.b₂⟩ ≤ ((ro₁ C v:ℕ):ℤ) := by
  unfold ro₁ ro₂ IC.roof colI
  simp only [claim_fd,term_hi h,term_hi h']
  have := cost_ge (fd v 6)
  change _ ≤ (((9223372036854775808000+fd v 1+(C.a₂*(fd v 3-140737488355328)+2097151999)/2097152000+(C.b₂*(fd v 5-140737488355328)+2097151999)/2097152000+
      (4*(fd v 6-140737488355328)+9999)/10000-(140737488355328+C.a₁*(140737488355328-fd v 3)/2097152000+C.b₁*(140737488355328-fd v 5)/2097152000):ℕ)):ℤ)
  generalize (C.a₂*(fd v 3-140737488355328)+2097151999)/2097152000 = y₁ at *
  generalize (C.b₂*(fd v 5-140737488355328)+2097151999)/2097152000 = y₂ at *
  generalize C.a₁*(140737488355328-fd v 3)/2097152000 = y₃ at *
  generalize C.b₁*(140737488355328-fd v 5)/2097152000 = y₄ at *
  omega

theorem mesh_dn {s w F F' : ℕ} {f g : ℤ} (hw : w ≤ 512) (h : (F:ℤ) ≤ 9223372036854775808000+f) (h' : (F':ℤ) ≤ 9223372036854775808000+g) :
    ((s*((512-w)*F+w*F')/4294967296000:ℕ):ℤ) ≤ meshLo s w f g+s*1099511627776 := by
  have e : ((512-w:ℕ):ℤ) = 512-w := by omega
  unfold meshLo mix
  rw [←Int.add_mul_ediv_right _ _ (by norm_num : (2048*2097152000:ℤ) ≠ 0)]
  push_cast
  rw [e]
  refine Int.ediv_le_ediv (by norm_num) ?_
  have h₁ : (512-(w:ℤ))*F ≤ (512-w)*(9223372036854775808000+f) := mul_le_mul_of_nonneg_left h (by omega)
  have h₂ : (w:ℤ)*F' ≤ w*(9223372036854775808000+g) := mul_le_mul_of_nonneg_left h' (by omega)
  have h₃ := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (Int.natCast_nonneg s)
  refine h₃.trans (le_of_eq ?_)
  ring
theorem mesh_up {s w F F' : ℕ} {f g : ℤ} (hw : w ≤ 512) (h : 9223372036854775808000+f ≤ (F:ℤ)) (h' : 9223372036854775808000+g ≤ (F':ℤ)) :
    meshHi s w f g+s*1099511627776 ≤ (((s*((512-w)*F+w*F')+4294967295999)/4294967296000:ℕ):ℤ) := by
  have e : ((512-w:ℕ):ℤ) = 512-w := by omega
  have h₀ : (((s*((512-w)*F+w*F')+4294967295999)/4294967296000:ℕ):ℤ) = cup (s*((512-w)*F+w*F')) 4294967296000 := by
    refine (Red.nc_cup (d:=4294967296000) (by norm_num) ?_ rfl).symm
    push_cast
    rw [e]
  rw [h₀]
  unfold meshHi mix cup
  have e₁ : -(-(s*((512-(w:ℤ))*f+w*g))/(2048*2097152000))+s*1099511627776 =
      -((-(s*((512-(w:ℤ))*f+w*g))+(-(s*1099511627776))*(2048*2097152000))/(2048*2097152000)) := by
    rw [Int.add_mul_ediv_right _ _ (by norm_num : (2048*2097152000:ℤ) ≠ 0)];ring
  rw [e₁]
  refine neg_le_neg (Int.ediv_le_ediv (by norm_num) ?_)
  have h₁ : (512-(w:ℤ))*(9223372036854775808000+f) ≤ (512-w)*F := mul_le_mul_of_nonneg_left h (by omega)
  have h₂ : (w:ℤ)*(9223372036854775808000+g) ≤ w*F' := mul_le_mul_of_nonneg_left h' (by omega)
  have h₃ := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (Int.natCast_nonneg s)
  have h₄ := neg_le_neg h₃
  refine h₄.trans (le_of_eq ?_)
  ring

/-- The two columns of a hint without a violation. -/
theorem cols_ok (hT : C.T.Good) {e w s g₁ g₂ : ℕ} (h : bad₂ C e w s g₁ g₂ = 0) :
    w ≤ 512 ∧ 0 < s ∧ (Nat.land e 255) < 180 ∧ ∃ v v', colE C e 0 = v ∧ colE C e 1 = v' ∧
      ∀ (ρ ξ : Measure ℝ) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ξ], Narrow ρ 0.0102 → Narrow ξ 0.0102 →
        ∀ y ∈ Icc (rn g₁) (rn g₂), (colI v).re.holds ρ ξ y (tn (Nat.land e 255)) ∧ (colI v').re.holds ρ ξ y (tn (Nat.land e 255)+0.1) := by
  unfold bad₂ gLo gHi bad at h
  have hb : blk C e = find C.T (Nat.shiftRight e 8) := by unfold blk;rw [seqN_eq]
  simp only [Nat.add_eq,Nat.sub_eq,Nat.mul_eq] at h
  cases hf : find C.T (Nat.shiftRight e 8) with
  | node => rw [hb,hf] at h;exact absurd h (by simp)
  | leaf R G n₀ V k =>
    rw [hb,hf] at h
    change 2097152*(G-R)-g₁+(g₂-2097152*(G+R))+bad₁ R G n₀ k (Nat.land e 255)+(w-512+(1-s)) = 0 at h
    unfold bad₁ at h
    simp only [Nat.add_eq,Nat.sub_eq] at h
    generalize hn : Nat.land e 255 = n at *
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ : 2097152*(G-R) ≤ g₁ ∧ g₂ ≤ 2097152*(G+R) ∧ n₀ ≤ n ∧ n+2 ≤ n₀+k ∧ n < 180 ∧ R ≤ G ∧ w ≤ 512 ∧ 0 < s := by
      refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega
    obtain ⟨s₁,s₂⟩ := split_e hn.symm h₅
    have a₁ : Col.entOf C.T e = ⟨Col.gapOf R G,n,colI (colV V (n-n₀))⟩ := by
      change C.T.at _ _ = _
      rw [find_at,hn,hf]
      exact pick_in h₃ (by omega)
    have a₂ : Col.entOf C.T (e+1) = ⟨Col.gapOf R G,n+1,colI (colV V (n+1-n₀))⟩ := by
      change C.T.at _ _ = _
      rw [find_at,s₁,s₂,hf]
      exact pick_in (by omega) (by omega)
    refine ⟨h₇,h₈,h₅,colV V (n-n₀),colV V (n+1-n₀),?_,?_,?_⟩
    · unfold colE;rw [hb,hf,hn];rfl
    · unfold colE;rw [hb,hf,hn];rfl
    intro ρ ξ _ _ hρ hξ y hy
    have e₁ := Col.entOf_ok hT e ρ ξ hρ hξ y
    have e₂ := Col.entOf_ok hT (e+1) ρ ξ hρ hξ y
    rw [a₁] at e₁
    rw [a₂] at e₂
    have hG : (Col.gapOf R G).re.has y := by
      have f₁ : ((G:ℤ)-R)*2097152 ≤ (g₁:ℤ) := by
        have : ((2097152*(G-R):ℕ):ℤ) ≤ g₁ := by exact_mod_cast h₁
        push_cast [Nat.cast_sub h₆] at this;linarith
      have f₂ : (g₂:ℤ) ≤ ((G:ℤ)+R)*2097152 := by
        have : (g₂:ℤ) ≤ ((2097152*(G+R):ℕ):ℤ) := by exact_mod_cast h₂
        push_cast at this;linarith
      constructor
      · refine (rd_mono f₁).trans ?_
        rw [rn_rd];exact hy.1
      refine le_trans ?_ (rd_mono f₂)
      rw [rn_rd];exact hy.2
    have e₂' := e₂ hG
    simp only [tn_succ] at e₂'
    exact ⟨e₁ hG,e₂'⟩

/-! ### One-sided force bounds -/
theorem stencil_lo {F : ForceFrame} (s : Spot G TT a p q) (hs : F.valid) (hl : 0 < F.L) (hr : 0 < F.R)
    (hx : F.hit (leftN s.ht a) a p q (μ TT p q-μ TT a p) (μ TT a p-μ TT (leftN s.ht a) a) (rightGap s.ht p q))
    {u : Stencil} (hu : u.valid F F.b F.j) : F.pressureLo u ≤ averageForce classical TT p := by
  have ho := orientations_of_passages all_passages103
  have h₀ := ForceFrame.physical s.ht ho canonical_main later132 s.hw s.ha s.hp s.hq s.hn s.hm hs hx
  obtain ⟨w,x⟩ := pair s.ht (ho _ s.ht).1 (canonical_main _ s.ht) (later132 _ s.ht) s.hw s.ha s.hp s.hq s.hn s.hm
  have h₁ := all_slopes s.ht (ho _ s.ht).1 (canonical_main _ s.ht) (later132 _ s.ht) s.hw.1 (s.hn.1.le.trans s.hw.2) s.ha s.hp s.hn
  have h₂ := all_slopes s.ht (ho _ s.ht).1 (canonical_main _ s.ht) (later132 _ s.ht) (s.hw.1.trans s.hm.1.le) s.hw.2 s.hp s.hq s.hm
  obtain ⟨hc',hg,hL,hR,_⟩ := hx
  have h₃ := (stencil_mesh s.ht w x h₁ h₂ hc' hg hL hR hl hr hu).1
  exact (sub_le_sub_right h₃ _).trans h₀.1
theorem stencil_hi {F : ForceFrame} (s : Spot G TT a p q) (hs : F.valid) (hl : 0 < F.L) (hr : 0 < F.R)
    (hx : F.hit (leftN s.ht a) a p q (μ TT p q-μ TT a p) (μ TT a p-μ TT (leftN s.ht a) a) (rightGap s.ht p q))
    {u : Stencil} {b j : ℝ} (hu : u.valid F b j) (hb : F.B ≤ b) (hj : F.J ≤ j) (eb : b = F.B) (ej : j = F.J) :
    averageForce classical TT p ≤ F.pressureHi u := by
  subst eb ej
  have ho := orientations_of_passages all_passages103
  have h₀ := ForceFrame.physical s.ht ho canonical_main later132 s.hw s.ha s.hp s.hq s.hn s.hm hs hx
  obtain ⟨w,x⟩ := pair s.ht (ho _ s.ht).1 (canonical_main _ s.ht) (later132 _ s.ht) s.hw s.ha s.hp s.hq s.hn s.hm
  have h₁ := all_slopes s.ht (ho _ s.ht).1 (canonical_main _ s.ht) (later132 _ s.ht) s.hw.1 (s.hn.1.le.trans s.hw.2) s.ha s.hp s.hn
  have h₂ := all_slopes s.ht (ho _ s.ht).1 (canonical_main _ s.ht) (later132 _ s.ht) (s.hw.1.trans s.hm.1.le) s.hw.2 s.hp s.hq s.hm
  obtain ⟨hc',hg,hL,hR,_⟩ := hx
  have h₃ := (stencil_mesh s.ht w x h₁ h₂ hc' hg hL hR hl hr hu).2
  exact h₀.2.trans (add_le_add h₃ le_rfl)
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Fast
