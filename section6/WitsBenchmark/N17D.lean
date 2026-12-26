/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.N17C

@[expose] public section

/-! Fast E.17: the two bounds of the offset from the force. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Fast
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Wits.Gaussian.V14.Staircase.Central77
open Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
open Col (seqN seqN_eq BT colV claim)
open Red (colI)
open Wits.Gaussian.V14.Outer (interval_mass_pos)
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
variable {G : Book} {TT : ℝ → ℝ} {a p q κ : ℝ} {C : FN} {x : Env} {c₁ c₂ : ℕ} {g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂ : ℕ}

theorem tail_strict {r s : ℝ} (h : r < s) : Q₀ s < Q₀ r := by
  have h₁ : 0 < weight r s := interval_mass_pos classical h
  have h₂ := weight_tail h
  linarith only [h₁,h₂]
/-- Everything that is known about one interval and one cut. -/
structure Sit (C : FN) (x : Env) (c₁ c₂ : ℕ) (κ : ℝ) (s : Spot G TT a p q) : Prop where
  f : FB C x c₁ c₂
  t : Tail κ
  T : C.T.Good
  num : x.k.Num
  kn : Known s x.k
  pc : 0 ≤ x.k.piece.lo
  K : 0 ≤ rd x.k.K

theorem va_ok (f : FB C x c₁ c₂) : x.k.va = ⟨(C.a₁:ℤ),(C.a₂:ℤ)⟩ := by rw [←f.a₁,←f.a₂]
theorem vb_ok (f : FB C x c₁ c₂) : x.k.vb = ⟨(C.b₁:ℤ),(C.b₂:ℤ)⟩ := by rw [←f.b₁,←f.b₂]
theorem vz_le (c : ℕ) : Risk.vz c ≤ 2097152000 := by unfold Risk.vz;cases Nat.ble 2 c <;> cases Nat.ble 1 c <;> norm_num

/-- The columns of a hint form a stencil. -/
theorem sten_ok {e w s n : ℕ} (hs : 0 < s) (hw : w ≤ 512) (hn : n = Nat.land e 255) {v v' : ℕ} {F : ForceFrame} (h₁ : F.g = rn g₁) (h₂ : F.H = rn g₂)
    (h : ∀ (ρ ξ : Measure ℝ) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ξ], Narrow ρ 0.0102 → Narrow ξ 0.0102 →
        ∀ y ∈ Icc (rn g₁) (rn g₂), (colI v).re.holds ρ ξ y (tn (Nat.land e 255)) ∧ (colI v').re.holds ρ ξ y (tn (Nat.land e 255)+0.1)) :
    (Stencil.mk (tn n) (colI v).re (colI v').re).valid F (big s n w) (small s n w) := by
  have hs' : (0:ℤ) < s := by exact_mod_cast hs
  have hp := rd_pos hs'
  refine ⟨mul_pos hp (Real.exp_pos _),mul_pos hp (Real.exp_pos _),?_,?_⟩
  · rw [mass_log hs'];exact th_mem hw
  intro ρ ξ _ _ hρ hξ y hy
  rw [h₁,h₂] at hy
  rw [hn]
  exact h ρ ξ hρ hξ y hy

theorem lin_lo {FL DD FO M Y N RD SR T HG E DR G₀ G₂ : ℝ} (h₁ : FL-DD ≤ FO) (h₂ : M ≤ FL) (h₃ : Y ≤ M+N) (h₄ : DD ≤ RD)
    (h₅ : FO-DR+32.768 ≤ SR+T) (h₆ : G₂/2 ≤ HG) (h₇ : DR = G₀/2-E) (h₈ : G₀ ≤ G₂) : E+32.768 ≤ HG+SR+(RD+(N+T))-Y := by linarith
theorem lin_hi {FL DD FO M Y N RD SR T HG E DR G₀ G₂ : ℝ} (h₁ : FO ≤ FL+DD) (h₂ : FL ≤ M) (h₃ : M+N ≤ Y) (h₄ : DD ≤ RD)
    (h₅ : SR+T ≤ FO-DR+32.768) (h₆ : HG ≤ G₂/2) (h₇ : DR = G₀/2-E) (h₈ : G₂ ≤ G₀) : HG+(SR+(T+N))-(Y+RD) ≤ E+32.768 := by linarith

theorem lo_ok {s : Spot G TT a p q} (S : Sit C x c₁ c₂ κ s) (iv : Iv C g₁ L₁ L₂ R₁ R₂)
    (h : Hs (stats TT a p q) g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂) (v : ℕ) :
    (stats TT a p q).e+32.768 ≤ rn (loN C v g₁ g₂ o₂ L₁ L₂ R₁) := by
  obtain ⟨f,t,hT,num,kn,pc,_⟩ := S
  unfold loN lo₁ lo₂ lo₃ lo₄
  simp only [seqN_eq,Nat.add_eq,Nat.sub_eq,Nat.mul_eq]
  generalize Nat.land (Nat.shiftRight v 3) 1048575 = e
  generalize Nat.land (Nat.shiftRight v 23) 1023 = w
  generalize Nat.shiftRight v 33 = m
  generalize hB : cx m (Nat.succ (pp (Nat.land e 255) w)) = b
  generalize hJ : cx m (Nat.succ (mm (Nat.land e 255) w)) = j
  have hL₁ : 0 < L₁ := lt_of_lt_of_le f.n₁ iv.l₁
  have hR₁ : 0 < R₁ := lt_of_lt_of_le f.n₃ iv.r₁
  have hL : p-a ∈ Icc (rn L₁) (rn L₂) := ⟨h.L₁,h.L₂⟩
  have hR : q-p ∈ Icc (rn R₁) (rn R₂) := ⟨h.R₁,h.R₂⟩
  have hL₂ : L₁ ≤ L₂ := by
    have := hL.1.trans hL.2
    rw [←rn_rd,←rn_rd,rd_le_iff] at this
    exact_mod_cast this
  have hR₂ : R₁ ≤ R₂ := by
    have := hR.1.trans hR.2
    rw [←rn_rd,←rn_rd,rd_le_iff] at this
    exact_mod_cast this
  rw [show Nat.shiftRight (C.cx-L₂) 20 = (c₂+137438953472-L₂)/1048576 by rw [f.cx];exact shr _ 20,
    show Nat.shiftRight (C.ca-L₁) 20 = (c₁+137440002047-L₁)/1048576 by rw [f.ca];exact shr _ 20,
    show Nat.shiftRight (C.cr+R₁) 20 = (c₁+R₁)/1048576 by rw [f.cr];exact shr _ 20,show Nat.shiftRight g₁ 22 = g₁/4194304 from shr _ 22]
  generalize hqa : qlB ((c₁+137440002047-L₁)/1048576) = qa
  generalize hV : (b+2097152000)*C.Qa-qa*2097152000+(j-2097152000+(qhP ((c₁+R₁)/1048576)*2097152000-(2097152000-j)*C.Qb))+bad₂ C e w m g₁ g₂ = V
  change _ ≤ rn (o₂-(o₂-(_+V*o₂)))
  rw [nmin,rn_min]
  refine le_min h.o₂ ?_
  rcases Nat.eq_zero_or_pos V with hV₀|hV₀
  swap
  · refine h.o₂.trans (rn_mono ?_)
    exact (Nat.le_mul_of_pos_left o₂ hV₀).trans (Nat.le_add_left _ _)
  subst hV₀
  obtain ⟨v₁,v₂,v₃,v₄⟩ : (b+2097152000)*C.Qa ≤ qa*2097152000 ∧ j ≤ 2097152000 ∧ qhP ((c₁+R₁)/1048576)*2097152000 ≤ (2097152000-j)*C.Qb ∧
      bad₂ C e w m g₁ g₂ = 0 := by
    refine ⟨?_,?_,?_,?_⟩ <;> omega
  obtain ⟨hw,hm,hn,y₁,y₂,ey₁,ey₂,hcol⟩ := cols_ok hT v₄
  have e₀ : flE C e 0 = fl₁ C y₁ := by unfold flE;rw [ey₁]
  have e₁ : flE C e 1 = fl₁ C y₂ := by unfold flE;rw [ey₂]
  rw [e₀,e₁]
  -- masses
  have hm' : (0:ℤ) < m := by exact_mod_cast hm
  have sp := rd_pos hm'
  have eb : big m (Nat.land e 255) w ≤ rn b := by
    rw [←hB]
    refine le_trans ?_ (cx_ge _ _)
    unfold big
    rw [rn_rd]
    exact mul_le_mul_of_nonneg_left (pp_up hn hw) (rn_nn _)
  have ej : small m (Nat.land e 255) w ≤ rn j := by
    rw [←hJ]
    refine le_trans ?_ (cx_ge _ _)
    unfold small
    rw [rn_rd]
    exact mul_le_mul_of_nonneg_left (mm_up hn hw) (rn_nn _)
  have pb : 0 < big m (Nat.land e 255) w := mul_pos sp (Real.exp_pos _)
  have pj : 0 < small m (Nat.land e 255) w := mul_pos sp (Real.exp_pos _)
  have cp := f.pos kn
  have b₂ : rn b ≤ priorRatio (rn c₁-rn L₁) (rn c₁) := by
    have k₁ := t.loB c₁ L₁ (by have := iv.l₂;have := f.n₂;omega)
    rw [hqa] at k₁
    have k₂ : ((b:ℝ)+2097152000)*C.Qa ≤ qa*2097152000 := by exact_mod_cast v₁
    have k₃ := mul_le_mul_of_nonneg_left (f.hQa t) (by positivity : (0:ℝ) ≤ (b:ℝ)+2097152000)
    have k₄ : κ*((b+2097152000)*Q₀ (rn c₁)) ≤ κ*(Q₀ (rn c₁-rn L₁)*2097152000) := by linarith only [k₁,k₂,k₃]
    have k₅ := le_of_mul_le_mul_left k₄ t.pos
    unfold priorRatio
    rw [le_div_iff₀ (Qp _)]
    have k₆ : rn b*Q₀ (rn c₁) = b*Q₀ (rn c₁)/2097152000 := by unfold rn;ring
    rw [k₆,div_le_iff₀ (by norm_num)]
    linarith only [k₅]
  have j₂ : rn j ≤ 1-ratioQ (rn c₁) (rn c₁+rn R₁) := by
    have k₁ := t.hi (c₁+R₁)
    rw [rn_add] at k₁
    have k₂ : (qhP ((c₁+R₁)/1048576):ℝ)*2097152000 ≤ (2097152000-(j:ℝ))*C.Qb := by
      have : ((qhP ((c₁+R₁)/1048576)*2097152000:ℕ):ℝ) ≤ (((2097152000-j)*C.Qb:ℕ):ℝ) := by exact_mod_cast v₃
      push_cast [Nat.cast_sub v₂] at this
      exact this
    have k₀ : (j:ℝ) ≤ 2097152000 := by exact_mod_cast v₂
    have k₃ := mul_le_mul_of_nonneg_left (f.hQb t) (by linarith only [k₀] : (0:ℝ) ≤ 2097152000-(j:ℝ))
    have k₄ : κ*(Q₀ (rn c₁+rn R₁)*2097152000) ≤ κ*((2097152000-(j:ℝ))*Q₀ (rn c₁)) := by linarith only [k₁,k₂,k₃]
    have k₅ := le_of_mul_le_mul_left k₄ t.pos
    change rn j ≤ 1-Q₀ (rn c₁+rn R₁)/Q₀ (rn c₁)
    have k₆ : Q₀ (rn c₁+rn R₁)/Q₀ (rn c₁) ≤ 1-rn j := by
      rw [div_le_iff₀ (Qp _)]
      have : (1-rn j)*Q₀ (rn c₁) = (2097152000-(j:ℝ))*Q₀ (rn c₁)/2097152000 := by unfold rn;ring
      rw [this,le_div_iff₀ (by norm_num)]
      exact k₅
    linarith only [k₆]
  -- the frame
  have c₁₂ : rn c₁ ≤ rn c₂ := cp.1.trans cp.2
  have pr₁ := f.mBd_ok t iv.l₂ rfl
  have hBn : mBd C (qhB ((c₂+137438953472-L₂)/1048576)) ≤ C.Bm := mBd_le _
  generalize mBd C (qhB ((c₂+137438953472-L₂)/1048576)) = Bn at *
  have pr₂ : priorRatio (rn c₁-rn L₁) (rn c₁) ≤ priorRatio (rn c₂-rn L₂) (rn c₂) :=
    (prior_box cp hL (rn_nn _)).1.trans (prior_box cp hL (rn_nn _)).2
  have hx₀ : (F : ForceFrame) → F = ⟨rn c₁,rn c₂,rn g₁,rn g₂,rn L₁,rn L₂,rn R₁,rn R₂,rd x.k.K,rd x.k.gl,rd x.k.gr,
      big m (Nat.land e 255) w,rn Bn,small m (Nat.land e 255) w,1⟩ →
      F.pressureLo ⟨tn (Nat.land e 255),(colI y₁).re,(colI y₂).re⟩ ≤ averageForce classical TT p := by
    intro F hF
    subst hF
    refine stencil_lo s ?_ (rn_pos hL₁) (rn_pos hR₁) ?_ (sten_ok hm hw rfl rfl rfl hcol)
    · refine ⟨?_,rn_nn _,rn_nn _,pb,pj,(rn_mono hBn).trans f.Bs',le_rfl,eb.trans b₂,?_,ej.trans j₂,?_⟩
      · exact le_trans (by norm_num [rn]) (rn_mono iv.g)
      · exact ((min_le_right _ _).trans (min_le_left _ _)).trans pr₁
      change 1-Q₀ _/Q₀ _ ≤ 1
      have : 0 ≤ Q₀ (rn c₂+rn R₂)/Q₀ (rn c₂) := (div_pos (Qp _) (Qp _)).le
      linarith only [this]
    exact ⟨cp,⟨h.g₁,h.g₂⟩,hL,hR,kn.width,kn.lgap,kn.rgap⟩
  have main := hx₀ _ rfl
  have va := num.left (rn L₁) (rn L₂) (by rw [f.m₁,rn_rd];exact rn_mono iv.l₁) (by rw [f.m₂,rn_rd];exact rn_mono iv.l₂) (rn_pos hL₁) (rn_mono hL₂)
  have vb := num.right (rn R₁) (rn R₂) (by rw [f.m₃,rn_rd];exact rn_mono iv.r₁) (by rw [f.m₄,rn_rd];exact rn_mono iv.r₂) (rn_pos hR₁) (rn_mono hR₂)
  rw [f.lo,f.hi] at va vb
  have a4 := f.a₄.trans (vz_le _)
  have b4 := f.b₄.trans (vz_le _)
  have m₁ : rd (meshLo m w ((colI y₁).floor x.k.va x.k.vb) ((colI y₂).floor x.k.va x.k.vb)) ≤
      (Stencil.mk (tn (Nat.land e 255)) (colI y₁).re (colI y₂).re).floor
        ⟨rn c₁,rn c₂,rn g₁,rn g₂,rn L₁,rn L₂,rn R₁,rn R₂,rd x.k.K,rd x.k.gl,rd x.k.gr,
          big m (Nat.land e 255) w,rn Bn,small m (Nat.land e 255) w,1⟩
        (big m (Nat.land e 255) w) (small m (Nat.land e 255) w) := by
    unfold Stencil.floor lowMesh
    rw [mass_root hm',mass_log hm']
    exact mesh_lo hm' hw (IC.floor_ok _ va.1 va.2 vb.1 vb.2) (IC.floor_ok _ va.1 va.2 vb.1 vb.2)
  have m₂ := mesh_dn (s:=m) hw (fl₁_le f.a₃ f.b₃ a4 b4 y₁) (fl₁_le f.a₃ f.b₃ a4 b4 y₂)
  rw [←va_ok f,←vb_ok f] at m₂
  have m₃ := rd_mono m₂
  rw [rd_add,rn_rd] at m₃
  have dd := ded_ok (g₂:=g₂) f num iv.g pb.le pj.le ((eb.trans b₂).trans (pr₂.trans pr₁)) (ej.trans (j₂.trans (by
    change 1-Q₀ _/Q₀ _ ≤ 1
    have : 0 ≤ Q₀ (rn c₁+rn R₁)/Q₀ (rn c₁) := (div_pos (Qp _) (Qp _)).le
    linarith only [this])))
  unfold ForceFrame.pressureLo ForceFrame.deducted at main
  (try dsimp only at main)
  have sr := src_up f t kn pc hR.1 rfl
  have hf := rn_half_up g₂
  have hl := (Sweep.law TT a p q).right
  have hg := h.g₂
  rw [Nat.zero_mul,Nat.add_zero]
  refine le_trans ?_ (rn_sub_ge _ _)
  change _ ≤ rn ((g₂+1)/2+((qhP ((c₁+R₁)/1048576)*2097152000+(C.Qb-1))/C.Qb*C.P₂+2097151999)/2097152000+
    ((g₂+2097152000)*((Bn+2097152000)*lsA C (g₁/4194304))/202824096036516704239472512860160000+(lsB C (g₁/4194304)+(m*1099511627776+C.t₂))))-
      rn (m*((512-w)*fl₁ C y₁+w*fl₁ C y₂)/4294967296000)
  rw [←Nat.add_assoc ((g₂+2097152000)*((Bn+2097152000)*lsA C (g₁/4194304))/202824096036516704239472512860160000),rn_add,rn_add,rn_add (_+_) (_+_),rn_add (m*1099511627776)]
  have e₅ : rd ((m:ℤ)*1099511627776) = rn (m*1099511627776) := by rw [←rn_rd];push_cast;rfl
  rw [e₅] at m₃
  exact lin_lo main m₁ m₃ dd sr hf hl hg

theorem hi_ok {s : Spot G TT a p q} (S : Sit C x c₁ c₂ κ s) (iv : Iv C g₁ L₁ L₂ R₁ R₂)
    (h : Hs (stats TT a p q) g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂) (v : ℕ) :
    rn (hiN C v g₁ g₂ o₁ L₂ R₂) ≤ (stats TT a p q).e+32.768 := by
  obtain ⟨f,t,hT,num,kn,pc,hK⟩ := S
  unfold hiN hi₁ hi₂ hi₃
  simp only [seqN_eq,Nat.add_eq,Nat.sub_eq,Nat.mul_eq]
  generalize Nat.land (Nat.shiftRight v 3) 1048575 = e
  generalize Nat.land (Nat.shiftRight v 23) 1023 = w
  generalize Nat.shiftRight v 33 = m
  generalize hB : fx m (Nat.pred (pp (Nat.land e 255) w)) = b
  generalize hJ : fx m (Nat.pred (mm (Nat.land e 255) w)) = j
  generalize hB' : cx m (Nat.succ (pp (Nat.land e 255) w)) = b'
  generalize hJ' : cx m (Nat.succ (mm (Nat.land e 255) w)) = j'
  have hL₁ : 0 < L₁ := lt_of_lt_of_le f.n₁ iv.l₁
  have hR₁ : 0 < R₁ := lt_of_lt_of_le f.n₃ iv.r₁
  have hL : p-a ∈ Icc (rn L₁) (rn L₂) := ⟨h.L₁,h.L₂⟩
  have hR : q-p ∈ Icc (rn R₁) (rn R₂) := ⟨h.R₁,h.R₂⟩
  have hL₂ : L₁ ≤ L₂ := by
    have := hL.1.trans hL.2
    rw [←rn_rd,←rn_rd,rd_le_iff] at this
    exact_mod_cast this
  have hR₂ : R₁ ≤ R₂ := by
    have := hR.1.trans hR.2
    rw [←rn_rd,←rn_rd,rd_le_iff] at this
    exact_mod_cast this
  have he₀ : 0 ≤ (stats TT a p q).e+32.768 := (rn_nn o₁).trans h.o₁
  rw [show Nat.shiftRight (C.cx-L₂) 20 = (c₂+137438953472-L₂)/1048576 by rw [f.cx];exact shr _ 20,
    show Nat.shiftRight (C.cy+R₂) 20 = (c₂+R₂+1048575)/1048576 by rw [f.cy,Nat.add_right_comm];exact shr _ 20,show Nat.shiftRight g₁ 22 = g₁/4194304 from shr _ 22]
  generalize hqa : qhB ((c₂+137438953472-L₂)/1048576) = qx
  generalize hqy : qlP ((c₂+R₂+1048575)/1048576) = qy
  generalize hV : qx*2097152000-(b+2097152000)*C.Qd+((2097152000-j)*C.Qc-qy*2097152000)+(b'-C.Bm+(j'-2097152000))+bad₂ C e w m g₁ g₂ = V
  change rn (o₁+(_*(1-V)-o₁)) ≤ _
  rw [nmax,rn_max]
  refine max_le h.o₁ ?_
  rcases Nat.eq_zero_or_pos V with hV₀|hV₀
  swap
  · rw [Nat.sub_eq_zero_of_le hV₀,Nat.mul_zero]
    exact (by norm_num [rn] : rn 0 ≤ 0).trans he₀
  subst hV₀
  obtain ⟨v₁,v₂,v₃,v₄,v₅⟩ : qx*2097152000 ≤ (b+2097152000)*C.Qd ∧ (2097152000-j)*C.Qc ≤ qy*2097152000 ∧ b' ≤ C.Bm ∧ j' ≤ 2097152000 ∧
      bad₂ C e w m g₁ g₂ = 0 := by
    refine ⟨?_,?_,?_,?_,?_⟩ <;> omega
  obtain ⟨hw,hm,hn,y₁,y₂,ey₁,ey₂,hcol⟩ := cols_ok hT v₅
  have e₀ : roE C e 0 = ro₁ C y₁ := by unfold roE;rw [ey₁]
  have e₁ : roE C e 1 = ro₁ C y₂ := by unfold roE;rw [ey₂]
  rw [e₀,e₁,Nat.sub_zero,Nat.mul_one]
  -- masses
  have hm' : (0:ℤ) < m := by exact_mod_cast hm
  have sp := rd_pos hm'
  have eb : big m (Nat.land e 255) w ≤ rn b' := by
    rw [←hB']
    refine le_trans ?_ (cx_ge _ _)
    unfold big
    rw [rn_rd]
    exact mul_le_mul_of_nonneg_left (pp_up hn hw) (rn_nn _)
  have ej : small m (Nat.land e 255) w ≤ rn j' := by
    rw [←hJ']
    refine le_trans ?_ (cx_ge _ _)
    unfold small
    rw [rn_rd]
    exact mul_le_mul_of_nonneg_left (mm_up hn hw) (rn_nn _)
  have fb : rn b ≤ big m (Nat.land e 255) w := by
    rw [←hB]
    refine (fx_le _ _).trans ?_
    unfold big
    rw [rn_rd]
    exact mul_le_mul_of_nonneg_left (pp_dn hn hw) (rn_nn _)
  have fj : rn j ≤ small m (Nat.land e 255) w := by
    rw [←hJ]
    refine (fx_le _ _).trans ?_
    unfold small
    rw [rn_rd]
    exact mul_le_mul_of_nonneg_left (mm_dn hn hw) (rn_nn _)
  have pb : 0 < big m (Nat.land e 255) w := mul_pos sp (Real.exp_pos _)
  have pj : 0 < small m (Nat.land e 255) w := mul_pos sp (Real.exp_pos _)
  have B₁ : big m (Nat.land e 255) w ≤ rn C.Bm := eb.trans (rn_mono v₃)
  have J₁ : small m (Nat.land e 255) w ≤ 1 := ej.trans ((rn_mono v₄).trans (by norm_num [rn]))
  have cp := f.pos kn
  have b₂ : priorRatio (rn c₂-rn L₂) (rn c₂) ≤ rn b := by
    have k₁ := t.hiB c₂ L₂ (by have := iv.l₂;have := f.n₂;omega)
    rw [hqa] at k₁
    have k₂ : (qx:ℝ)*2097152000 ≤ ((b:ℝ)+2097152000)*C.Qd := by exact_mod_cast v₁
    have k₃ := mul_le_mul_of_nonneg_left (f.hQd t) (by positivity : (0:ℝ) ≤ (b:ℝ)+2097152000)
    have k₄ : κ*(Q₀ (rn c₂-rn L₂)*2097152000) ≤ κ*((b+2097152000)*Q₀ (rn c₂)) := by linarith only [k₁,k₂,k₃]
    have k₅ := le_of_mul_le_mul_left k₄ t.pos
    unfold priorRatio
    rw [div_le_iff₀ (Qp _)]
    have k₆ : rn b*Q₀ (rn c₂) = b*Q₀ (rn c₂)/2097152000 := by unfold rn;ring
    rw [k₆,le_div_iff₀ (by norm_num)]
    linarith only [k₅]
  have j₂ : 1-ratioQ (rn c₂) (rn c₂+rn R₂) ≤ rn j := by
    have k₁ := t.lo (c₂+R₂)
    rw [rn_add,hqy] at k₁
    have k₂ : ((2097152000-j:ℕ):ℝ)*C.Qc ≤ (qy:ℝ)*2097152000 := by exact_mod_cast v₂
    have k₀ := sub_ge 2097152000 j
    have k₃ := mul_le_mul_of_nonneg_left (f.hQc t) (Nat.cast_nonneg (2097152000-j) : (0:ℝ) ≤ _)
    have k₄ : κ*(((2097152000-j:ℕ):ℝ)*Q₀ (rn c₂)) ≤ κ*(Q₀ (rn c₂+rn R₂)*2097152000) := by linarith only [k₁,k₂,k₃]
    have k₅ := le_of_mul_le_mul_left k₄ t.pos
    change 1-Q₀ (rn c₂+rn R₂)/Q₀ (rn c₂) ≤ rn j
    have k₆ : ((2097152000-j:ℕ):ℝ)/2097152000 ≤ Q₀ (rn c₂+rn R₂)/Q₀ (rn c₂) := by
      rw [div_le_div_iff₀ (by norm_num) (Qp _)]
      exact k₅
    have k₇ : 1-rn j ≤ ((2097152000-j:ℕ):ℝ)/2097152000 := by
      rw [le_div_iff₀ (by norm_num)]
      unfold rn
      push_cast at k₀
      linarith only [k₀]
    linarith only [k₆,k₇]
  -- the frame
  have wide : leftN s.ht a < a := (leftN_spec s.ht a).2.1
  have pb' : 0 < priorRatio (rn c₁-rn L₁) (rn c₁) := by
    have := rn_pos hL₁
    exact div_pos (sub_pos.mpr (tail_strict (by linarith only [this]))) (Qp _)
  have pj' : 0 < 1-ratioQ (rn c₁) (rn c₁+rn R₁) := by
    have h₀ := rn_pos hR₁
    have : Q₀ (rn c₁+rn R₁)/Q₀ (rn c₁) < 1 := (div_lt_one (Qp _)).mpr (tail_strict (by linarith only [h₀]))
    exact sub_pos.mpr this
  have hx₀ : (F : ForceFrame) → F = ⟨rn c₁,rn c₂,rn g₁,rn g₂,rn L₁,rn L₂,rn R₁,rn R₂,rd x.k.K,rd x.k.gl,rd x.k.gr,
      priorRatio (rn c₁-rn L₁) (rn c₁),big m (Nat.land e 255) w,1-ratioQ (rn c₁) (rn c₁+rn R₁),small m (Nat.land e 255) w⟩ →
      averageForce classical TT p ≤ F.pressureHi ⟨tn (Nat.land e 255),(colI y₁).re,(colI y₂).re⟩ := by
    intro F hF
    subst hF
    refine stencil_hi s ?_ (rn_pos hL₁) (rn_pos hR₁) ?_ (sten_ok hm hw rfl rfl rfl hcol) le_rfl le_rfl rfl rfl
    · refine ⟨?_,rn_nn _,rn_nn _,pb',pj',B₁.trans f.Bs',J₁,le_rfl,?_,le_rfl,j₂.trans fj⟩
      · exact le_trans (by norm_num [rn]) (rn_mono iv.g)
      · exact ((min_le_right _ _).trans (min_le_left _ _)).trans (b₂.trans fb)
    exact ⟨cp,⟨h.g₁,h.g₂⟩,hL,hR,kn.width,kn.lgap,kn.rgap⟩
  have main := hx₀ _ rfl
  have va := num.left (rn L₁) (rn L₂) (by rw [f.m₁,rn_rd];exact rn_mono iv.l₁) (by rw [f.m₂,rn_rd];exact rn_mono iv.l₂) (rn_pos hL₁) (rn_mono hL₂)
  have vb := num.right (rn R₁) (rn R₂) (by rw [f.m₃,rn_rd];exact rn_mono iv.r₁) (by rw [f.m₄,rn_rd];exact rn_mono iv.r₂) (rn_pos hR₁) (rn_mono hR₂)
  rw [f.lo,f.hi] at va vb
  have m₁ : (Stencil.mk (tn (Nat.land e 255)) (colI y₁).re (colI y₂).re).roof
        ⟨rn c₁,rn c₂,rn g₁,rn g₂,rn L₁,rn L₂,rn R₁,rn R₂,rd x.k.K,rd x.k.gl,rd x.k.gr,
          priorRatio (rn c₁-rn L₁) (rn c₁),big m (Nat.land e 255) w,1-ratioQ (rn c₁) (rn c₁+rn R₁),small m (Nat.land e 255) w⟩
        (big m (Nat.land e 255) w) (small m (Nat.land e 255) w) ≤
      rd (meshHi m w ((colI y₁).roof x.k.va x.k.vb) ((colI y₂).roof x.k.va x.k.vb)) := by
    unfold Stencil.roof highMesh
    rw [mass_root hm',mass_log hm']
    exact mesh_hi hm' hw (IC.roof_ok _ va.1 va.2 vb.1 vb.2) (IC.roof_ok _ va.1 va.2 vb.1 vb.2)
  have m₂ := mesh_up (s:=m) hw (ro₁_ge f.a₃ f.b₃ y₁) (ro₁_ge f.a₃ f.b₃ y₂)
  rw [←va_ok f,←vb_ok f] at m₂
  have m₃ := rd_mono m₂
  rw [rd_add,rn_rd] at m₃
  have dd := add_ok (g₂:=g₂) f num hK iv.g iv.l₁ iv.r₁ pb.le pj.le B₁ (M:=b'+j') (by rw [rn_add];exact add_le_add eb ej)
  unfold ForceFrame.pressureHi ForceFrame.added ForceFrame.external at main
  (try dsimp only at main)
  have sr := src_dn f t kn hR.2 rfl
  rw [hqy] at sr
  have hf := rn_half_dn g₁
  have hl := (Sweep.law TT a p q).right
  have hg := h.g₁
  change rn (g₁/2+(qy*2097152000/C.Qc*C.P₁/2097152000+(C.t₁+m*1099511627776))-
    ((m*((512-w)*ro₁ C y₁+w*ro₁ C y₂)+4294967295999)/4294967296000+
      ((g₂+2097152000)*((b'+j')*hsA (g₁/4194304))/5070602400912917605986812821504000+hsB C (g₁/4194304)))) ≤ _
  refine rn_sub_le ?_ he₀
  rw [rn_add (g₁/2),rn_add (qy*2097152000/C.Qc*C.P₁/2097152000),rn_add C.t₁,rn_add ((m*((512-w)*ro₁ C y₁+w*ro₁ C y₂)+4294967295999)/4294967296000)]
  have e₅ : rd ((m:ℤ)*1099511627776) = rn (m*1099511627776) := by rw [←rn_rd];push_cast;rfl
  rw [e₅] at m₃
  exact lin_hi main m₁ m₃ dd sr hf hl hg
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Fast
