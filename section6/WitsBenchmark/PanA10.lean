/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PanA9

@[expose] public section

/-! Lane A, file 10: `Front`, the moments and the sizes. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
noncomputable section
namespace PanPlan.A
open Real Finset
open Pan (Has Gd Pd Cd Cel Nd Is Runs N0 one combs comb nrm low TW15 nthL)
open Wits.Gaussian.V14.Outer (cheb evaluate ordinate)
open Wits.Gaussian.V14.Interpolation.Bernstein.Tables (Family cutPos blend density)
open Wits.Gaussian.V13.FixedPath (ruleNode ruleCoeff)
variable {m : ℕ} {D : Desc m} {g : Gd} {p : Pd} {shift : ℕ} {Ts : List ℕ} {As : List (List ℕ)}

/-! ### Entries of the lists of the panel -/
theorem cells_get (hF : Fits D g p) (i : Fin (m+1)) : p.cells.getD i.val [] = D.cells i ∧ p.cells.length = m+1 := by
  rw [hF.cells]; refine ⟨?_,List.length_ofFn⟩
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.2),List.getElem_ofFn]
theorem cuts_get (hF : Fits D g p) (i : Fin (m+2)) : p.cuts.getD i.val [] = D.cuts i ∧ p.cuts.length = m+2 := by
  rw [hF.cuts]; refine ⟨?_,List.length_ofFn⟩
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.2),List.getElem_ofFn]
theorem cd_get (hF : Fits D g p) (d0 : Cd) (i : Fin (m+1)) : (p.cd.getD i.val d0).c = D.C i ∧ |((p.cd.getD i.val d0).L:ℝ)/2^209-D.sh i*Real.log 2| ≤ 1/2^209 := by
  have h := f2_get hF.cd d0 (i := i.val) (by rw [List.length_finRange]; exact i.2)
  rw [List.getElem_finRange] at h
  exact ⟨h.1,h.2.2⟩
theorem C_le (hF : Fits D g p) (i : Fin (m+1)) : D.C i ≤ 2^20 := by
  have h : ∀ k ≤ m, D.c (m-k) ≤ 14200 := by
    intro k
    induction k with
    | zero => intro _; exact hF.right
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := (hF.gaps (m-(k+1)) (by omega)).1
      rw [show m-(k+1)+1 = m-k by omega] at h2; omega
  have h1 := h (m-i.val) (by omega)
  rw [show m-(m-i.val) = i.val by omega] at h1
  have e : D.c i.val = D.C i := by unfold Desc.c; rw [dif_pos i.2]
  rw [e] at h1; exact h1.trans (by norm_num)

/-! ### Values of the cuts and of the trial -/
def fc (D : Desc m) (i : Fin (m+2)) (v : ℝ) : ℝ := cutPos (D.X v) (D.cuts i)
theorem cut_ok (hD : D.Good) (hF : Fits D g p) (dt : Data D g p shift Ts) (i : Fin (m+2)) : CutOk ((combs Ts p.cuts).getD i.val 0) (fc D i) := by
  obtain ⟨h1,h2⟩ := cuts_get hF i
  refine ⟨?_,fun v hv => cut50 hD i (hD.range v hv)⟩
  have h := (combs_all Ts p.cuts).2 (dt.len.trans h2.symm) i.val (by rw [h2]; exact i.2)
  rw [h1] at h
  obtain ⟨c,h3,h4⟩ := Runs.val (comb_near hD.range dt.ts (hF.widths.1 i) (C := 100) (by norm_num) (by norm_num) (cutC hD i)) h
  exact ⟨c,h3,fun v hv => (h4 v hv).trans (by norm_num)⟩
def y0 (D : Desc m) (i : Fin (m+1)) : ℝ := ((D.C i:ℝ)-8100)/135
def ff (D : Desc m) (i : Fin (m+1)) : ℕ → ℝ → ℝ := cf D.X (fun v => (D.F v).shift) (y0 D i) (D.cells i)
/-- what is known about the values of the trial of a cell -/
structure VAt (D : Desc m) (shift : ℕ) (Ts : List ℕ) (i : Fin (m+1)) (A V : List ℕ) : Prop where
  form : ∃ c0 cs v0, D.cells i = c0::cs ∧ V = v0::combs Ts cs ∧ ∀ (β : Type) (z : β) (k : ℕ → β), comb z Ts Pan.P0c (cZ shift (D.C i)) c0 k = k v0
  ok : VOk V (ff D i)
  off : ∀ z v : ℝ, Sg V (ff D i) z v = D.off i z v
  size : ∃ f : Bool, (f = true → End i) ∧ SizeOk f A V
  le : ∀ z v : ℝ, |z| ≤ 1.15 → |v| ≤ 1 → |D.off i z v| ≤ 0.2701 ∧ (¬End i → |D.off i z v| ≤ 0.2001)
theorem v_at (hD : D.Good) (hF : Fits D g p) (dt : Data D g p shift Ts) (hG : Pan.gate p As = true) (i : Fin (m+1)) : ∃ V, VAt D shift Ts i (As.getD i.val []) V := by
  obtain ⟨h1,h2⟩ := cells_get hF i
  obtain ⟨-,c0,cs,v0,h3,h4,h5,f,h6,h7⟩ := dt.gate.2 i.val (by rw [h2]; exact i.2) ⟨0,0,0⟩ As hG
  rw [h1] at h3; rw [(cd_get hF _ i).1] at h4; rw [h2] at h6
  have h6 : f = true → End i := fun h => (h6 h).imp id fun h => by omega
  have hw := hF.widths.2 i
  have hC := cellC hD i
  have V := fun (W : ℕ) (hW : W ≤ 2^114) (h : Pan.offN (v0::combs Ts cs) TW15 0 ≤ W) => V_ok (X := D.X) hD.range dt.ts dt.sh (C_le hF i) (c0 := c0) (cs := cs) (by rw [← h3]; exact hw.2.1)
    (by rw [← h3]; exact hw.2.2) (by rw [← h3]; exact hC) h4 h5 hW h
  rw [← h3] at V
  obtain ⟨k1,k2,k3⟩ := V 5607680607217613838812936035557703 (by norm_num) (h7.off.trans (by split_ifs <;> norm_num))
  have ho : ∀ z v : ℝ, Sg (v0::combs Ts cs) (ff D i) z v = D.off i z v := fun z v => by
    have : D.off i z v = Wits.Gaussian.V14.Outer.trial (D.cells i) (D.X v) z-(D.F v).shift-y0 D i := by
      unfold Desc.off Desc.F Family.r y0; rw [hD.phase,hD.cells]
    rw [this]; exact Sg_eq k2 hw.1 z v
  refine ⟨_,⟨c0,cs,v0,h3,rfl,h4⟩,k1,ho,⟨f,h6,h7⟩,fun z v hz hv => ⟨?_,fun hE => ?_⟩⟩
  · rw [← ho]; exact (k3 z v hz hv).trans (by norm_num)
  · have hf : ¬f = true := fun h => hE (h6 h)
    obtain ⟨_,_,k4⟩ := V 4153837486827862102824397063376076 (by norm_num) (h7.off.trans (by rw [if_neg hf]))
    rw [← ho]; exact (k4 z v hz hv).trans (by norm_num)

/-! ### Front -/
theorem cheb1 {z : ℝ} (hz : |z| ≤ 1) (k : ℕ) : |cheb k z| ≤ 1 := by
  have h := abs_le.mp hz
  rw [← cos_arccos h.1 h.2,cheb_cos]; exact abs_cos_le_one _
theorem node15 {n : Nd} {z w : ℝ} (h : NodeOk n z w) (hz : |z| ≤ 1.15) : NodeN n z w (fun k => (TW15.getD k 0:ℕ)/1024) :=
  ⟨h.len,h.t,h.a,h.b,h.q,hz,fun k hk => ⟨cheb15 hz hk,by unfold TW15; interval_cases k <;> norm_num⟩⟩
theorem node1 {n : Nd} {z w : ℝ} (h : NodeOk n z w) (hz : |z| ≤ 1) : NodeN n z w (fun _ => 1) :=
  ⟨h.len,h.t,h.a,h.b,h.q,hz.trans (by norm_num),fun k _ => ⟨cheb1 hz k,by norm_num⟩⟩

theorem ders_all (hD : D.Good) (hF : Fits D g p) (dt : Data D g p shift Ts) {n : ℕ} (hn : n < 21) :
    Has ((N0::one::Pan.ders p.x Ts.tail one N0 []).getD n 0) (fun v => deriv (cheb n) (D.X v)) (1/2^50) := by
  have h0 : DT D.X N0 0 := ⟨_,zero_is,fun v _ => by
    have e0 : cheb 0 = fun _ => (1:ℝ) := rfl
    rw [e0]; simp; positivity⟩
  have h1 : DT D.X one 1 := ⟨_,one_is,fun v _ => by
    have e1 : cheb 1 = fun x => (x:ℝ) := rfl
    rw [e1]; simp; positivity⟩
  have hl : Ts.tail.length = 20 := by rw [List.length_tail,dt.ts.1]
  have key : DT D.X ((N0::one::Pan.ders p.x Ts.tail one N0 []).getD n 0) n := by
    rcases ders_ok hD.range (ct_x hD hF) Ts.tail 0 one N0 [] (by rw [hl]) (fun j hj => by
      have := dt.ts.2 (j+1) (by omega)
      rw [show 0+1+j = j+1 by omega]
      have e : Ts.tail.getD j 0 = Ts.getD (j+1) 0 := by cases Ts <;> simp
      rw [e]; exact this) h1 h0 with h | ⟨M,h,h2,h3⟩
    · have := dt.ders; rw [h] at this; exact absurd this (by simp)
    · rw [h,List.reverse_nil,List.nil_append]
      match n with
      | 0 => exact h0
      | 1 => exact h1
      | n+2 => have := h3 n (by omega); rwa [show 0+2+n = n+2 by omega] at this
  obtain ⟨c,h2,h3⟩ := key
  refine h2.has fun v hv => (h3 v hv).trans ?_
  have : (3:ℝ)^n ≤ 3^20 := pow_le_pow_right₀ (by norm_num) (by omega)
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this (by positivity)) (by positivity)).trans (by norm_num)

theorem front (hD : D.Good) (hF : Fits D g p) (dt : Data D g p shift Ts) {V : Fin (m+1) → List ℕ} (hV : ∀ i, VAt D shift Ts i (As.getD i.val []) (V i)) :
    Front D p shift Ts (combs Ts p.cuts) (N0::one::Pan.ders p.x Ts.tail one N0 []) V where
  goT := dt.goT
  goS := dt.goS
  goP := fun z k => fL_eq z _ k
  goD := fun z k => fL_eq z _ k
  goV := fun i k => by
    obtain ⟨c0,cs,v0,h1,h2,h3⟩ := (hV i).form
    rw [h1,h2]
    exact (h3 Bool false _).trans (fL_eq _ _ _)
  move := Near.has dt.sh (by norm_num) fun v _ => rfl
  chebs := ⟨dt.ts.1,fun n hn => by
    obtain ⟨c,h1,h2⟩ := dt.ts.2 n hn
    refine h1.has fun v hv => (h2 v hv).trans ?_
    have : E5 n ≤ 2^32 := by interval_cases n <;> norm_num [E5]
    exact (div_le_div_of_nonneg_right this (by positivity)).trans (by norm_num)⟩
  ders := fun n hn => ders_all hD hF dt hn
  cut := ⟨dt.len,fun i => Near.has (cut_ok hD hF dt i).near (by norm_num) fun v _ => rfl⟩
  site := fun i n z w hz hn β bad k => by
    have c0 := cut_ok hD hF dt i.castSucc
    have c1 := cut_ok hD hF dt i.succ
    rcases site_near (node15 hn hz) (hV i).ok.1 (by norm_num) (hV i).ok.2 (by norm_num) (by norm_num) c0.near c1.near c0.size c1.size with h | ⟨s,X,h,h1,h2⟩
    · exact Or.inl (h β bad k)
    · refine Or.inr ⟨s,X,h β bad k,Near.has h1 ?_ fun v _ => ((hV i).off z v).symm,Near.has h2 (by norm_num) fun v _ => ?_⟩
      · norm_num [sum_range_succ,TW15]
      · unfold Family.input Desc.F; rw [hD.phase,hD.cuts]; rfl

/-! ### The moments -/
theorem amp_eq (hD : D.Good) (i : Fin (m+1)) (n : ℕ) (v : ℝ) : D.amp i n v = (fc D i.succ v-fc D i.castSucc v)/2*
    (∑ j, ruleCoeff j*(nE (D.sh i) (Xi (fc D i.castSucc) (fc D i.succ) (ruleNode j)) (D.off i (ruleNode j)) v*(4*D.off i (ruleNode j) v)^n))/2^16 := by
  have hs : √(2*π) ≠ 0 := by positivity
  unfold Desc.amp; rw [mul_sum,mul_sum,sum_div]
  refine sum_congr rfl fun j _ => ?_
  have e : (D.F v).nodeMass i j = ruleCoeff j*((fc D i.succ v-fc D i.castSucc v)/10*(1/√(2*π)*exp (-(Xi (fc D i.castSucc) (fc D i.succ) (ruleNode j) v)*(Xi (fc D i.castSucc) (fc D i.succ) (ruleNode j) v)/2))) := by
    unfold Family.nodeMass Desc.F; rw [hD.phase,hD.cuts]; rfl
  rw [e,nE]
  generalize Xi (fc D i.castSucc) (fc D i.succ) (ruleNode j) v = t
  generalize D.off i (ruleNode j) v = o
  rw [show -(t^2+o^2)/2 = -t*t/2+-(o^2/2) by ring,exp_add]
  field_simp; (try ring)

theorem weights : (∀ j, 0.002 ≤ ruleCoeff j ∧ |ruleNode j| ≤ 1) ∧ 0 ≤ ∑ j, ruleCoeff j ∧ ∑ j, ruleCoeff j ≤ 2.001 := by
  have h := fun j => Wits.Gaussian.V13.FixedPath.nodes_checked j
  refine ⟨fun j => ⟨(h j).1.le,(h j).2.le⟩,sum_nonneg fun j _ => by linarith [(h j).1],(sum_le_sum fun j _ => le_abs_self _).trans Wits.Gaussian.V14.Phase.Ellipse.Motion.weights⟩

theorem cellsT_eq (g : Gd) (p : Pd) (As : List (List ℕ)) : Pan.cellsT g p As = Pan.chebs false p.x fun Ts => Pan.mc false p.pin p.x1 fun shift =>
    Pan.fL false (combs Ts p.cuts) fun ps => Pan.eqCs (Pan.cells g.nds g.QN Ts shift p.cells ps p.cd) As := by cases g; cases p; rfl

theorem mom_at (hD : D.Good) (hF : Fits D g p) (dt : Data D g p shift Ts) (hG : Pan.gate p As = true) (hT : Pan.cellsT g p As = true) (i : Fin (m+1)) {V : List ℕ}
    (hV : VAt D shift Ts i (As.getD i.val []) V) : ∀ n < 21, ∃ c, Is ((As.getD i.val []).getD n 0) 23 c ∧
      ∀ v : ℝ, |v| ≤ 1 → |D.amp i n v-c v| ≤ momErr' n ∧ D.amp i 0 v ≤ 8.001/2^16 := by
  obtain ⟨h1,h2⟩ := cells_get hF i
  rw [cellsT_eq,dt.goT,dt.goS,fL_eq] at hT
  obtain ⟨A,V',q0,q1,sx,h3,h4⟩ := cells_ok _ _ _ _ ⟨0,0,0⟩ _ _ _ _ hT (dt.gate.2 i.val (by rw [h2]; exact i.2) ⟨0,0,0⟩ As hG).1 i.val (by rw [h2]; exact i.2)
  obtain ⟨c0,cs,v0,f1,f2,f3⟩ := hV.form
  obtain ⟨f,-,hS⟩ := hV.size
  obtain ⟨d1,d2⟩ := cd_get hF ⟨0,0,0⟩ i
  obtain ⟨w1,w2,w3⟩ := weights
  rw [h1,f1,hF.common.QN] at h3
  have hc0 := cut_ok hD hF dt i.castSucc
  have hc1 := cut_ok hD hF dt i.succ
  have hoff : ∀ z : ℝ, Sg V (ff D i) z = D.off i z := fun z => funext fun v => hV.off z v
  let jf : Fin 48 → ℝ × (ℝ → ℝ) × (ℝ → ℝ) := fun j => (ruleCoeff j,nE (D.sh i) (Xi (fc D i.castSucc) (fc D i.succ) (ruleNode j)) (D.off i (ruleNode j)),fun v => 4*D.off i (ruleNode j) v)
  have hj : List.Forall₂ (fun n j => NodeV (v0::combs Ts cs) ((combs Ts p.cuts).getD i.val 0) ((combs Ts p.cuts).getD (i.val+1) 0) (p.cd.getD i.val ⟨0,0,0⟩).L n j.1 j.2.1 j.2.2) g.nds ((List.finRange 48).map jf) := by
    rw [List.forall₂_map_right_iff]
    refine hF.common.nds.imp fun n j hn => ?_
    have := node_ok (node1 hn (w1 j).2) (w1 j).2 (w1 j).1 hV.ok hc0 hc1 (fun v hv => by rw [hoff]; exact (hV.le _ v ((w1 j).2.trans (by norm_num)) hv).1) (hF.exponents i) d2
    rw [hoff,f2] at this; exact this
  have hQ : (g.nds.map Nd.q).sum ≤ 2^120 := by
    have := sum_q g.nds ((List.finRange 48).map jf) (by
      rw [List.forall₂_map_right_iff]; exact hF.common.nds.imp fun n j hn => hn.q)
    rw [List.map_map] at this
    have e : ((List.finRange 48).map ((fun j : ℝ × (ℝ → ℝ) × (ℝ → ℝ) => j.1+1/2^104) ∘ jf)).sum = ∑ j, (ruleCoeff j+1/2^104) := fsum _
    rw [e,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at this
    have h5 : (((g.nds.map Nd.q).sum:ℕ):ℝ)/2^104 ≤ 2^16 := by refine this.trans ((add_le_add_left w3 _).trans ?_); norm_num
    rw [div_le_iff₀ (by positivity),← pow_add] at h5; exact_mod_cast h5
  obtain ⟨lam,l1,l2⟩ := cell_ok hc0 hc1 (by rw [d1]; exact f3) hj hQ h3 h4 hS.len
  have W : ((List.map jf (List.finRange 48)).map fun j => j.1).sum = ∑ j, ruleCoeff j := by rw [List.map_map]; exact fsum _
  have M : ∀ v, ((List.map jf (List.finRange 48)).map fun j => j.1*j.2.1 v).sum = ∑ j, ruleCoeff j*nE (D.sh i) (Xi (fc D i.castSucc) (fc D i.succ) (ruleNode j)) (D.off i (ruleNode j)) v :=
    fun v => by rw [List.map_map]; exact fsum _
  have S : ∀ v n, ((List.map jf (List.finRange 48)).map fun j => j.1*(j.2.1 v*j.2.2 v^n)).sum =
      ∑ j, ruleCoeff j*(nE (D.sh i) (Xi (fc D i.castSucc) (fc D i.succ) (ruleNode j)) (D.off i (ruleNode j)) v*(4*D.off i (ruleNode j) v)^n) :=
    fun v n => by rw [List.map_map]; exact fsum _
  simp only [W,M,S] at l2
  -- the estimate at one point
  have key : ∀ n < 21, ∃ c, Is ((As.getD i.val []).getD n 0) 23 c ∧ ∀ v : ℝ, |v| ≤ 1 → |D.amp i n v-c v| ≤ (1/2^16)*((aE n+1/2^90)*12.3+(bE n+1/2^90)*(D.amp i 0 v*2^16)+
      (4*(D.amp i 0 v*2^16)+2)/2^77+6.2*Pan.ep 104 (t2 n))+Pan.ep 120 (tm n) := by
    intro n hn
    obtain ⟨f',c,c1,c2⟩ := l2 n hn
    refine ⟨c,c1,fun v hv => ?_⟩
    obtain ⟨c3,c4⟩ := c2 v hv
    have G := geo hD i (hD.range v hv)
    have nn : ∀ j, 0 ≤ ruleCoeff j*nE (D.sh i) (Xi (fc D i.castSucc) (fc D i.succ) (ruleNode j)) (D.off i (ruleNode j)) v := fun j =>
      mul_nonneg (by linarith [(w1 j).1]) (by unfold nE; positivity)
    have a0 : D.amp i 0 v*2^16 = (fc D i.succ v-fc D i.castSucc v)/2*∑ j, ruleCoeff j*nE (D.sh i) (Xi (fc D i.castSucc) (fc D i.succ) (ruleNode j)) (D.off i (ruleNode j)) v := by
      rw [amp_eq hD]; simp only [pow_zero,mul_one]; exact div_mul_cancel₀ _ (by positivity)
    rw [a0,amp_eq hD]
    refine mom_num hn ⟨?_,?_⟩ (l1 v hv) ⟨w2,w3⟩ (sum_nonneg fun j _ => nn j) ?_ c3 c4
    · have := G.lo; unfold fc; linarith
    · have := G.hi; unfold fc; linarith
    · rw [mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
      rw [← mul_assoc,abs_mul,abs_of_nonneg (nn j),mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (nn j)
      have ho := (hV.le (ruleNode j) v ((w1 j).2.trans (by norm_num)) hv).1
      rw [abs_pow]
      have h4 : |4*D.off i (ruleNode j) v| ≤ 1.0804 := by rw [abs_mul,abs_of_pos (show (0:ℝ) < 4 by norm_num)]; linarith
      exact (pow_le_pow_left₀ (abs_nonneg _) h4 n).trans ((pow_le_pow_right₀ (by norm_num) (show n ≤ 20 by omega)).trans (by norm_num))
  have mass : ∀ v : ℝ, |v| ≤ 1 → D.amp i 0 v*2^16 ≤ 8.001 := fun v hv => by
    obtain ⟨c,c1,c2⟩ := key 0 (by norm_num)
    refine mass_num (c := c v) ?_ (by rw [mul_div_assoc,div_self (by positivity),mul_one]; exact c2 v hv)
    refine (le_abs_self _).trans ((PanPlan.A.Is.le_nrm c1 hv).trans ?_)
    have : (nrm ((As.getD i.val []).getD 0 0):ℝ) ≤ 2475880078570760549798248448 := by exact_mod_cast hS.top
    exact (div_le_div_of_nonneg_right this (by positivity)).trans (by norm_num)
  intro n hn
  obtain ⟨c,c1,c2⟩ := key n hn
  refine ⟨c,c1,fun v hv => ⟨mom_fin hn (mass v hv) (c2 v hv),?_⟩⟩
  rw [le_div_iff₀ (by positivity)]; exact mass v hv

theorem sizes_at (hD : D.Good) (hF : Fits D g p) (dt : Data D g p shift Ts) (hG : Pan.gate p As = true) (hT : Pan.cellsT g p As = true) (i : Fin (m+1)) {V : List ℕ}
    (hV : VAt D shift Ts i (As.getD i.val []) V) {v : ℝ} (hv : |v| ≤ 1) : 0.187/2^16 ≤ D.amp i 0 v ∧ D.amp i 0 v ≤ 8.001/2^16 ∧
      D.amp i 20 v ≤ 1.001/24*D.amp i 0 v ∧ (¬End i → D.amp i 20 v ≤ 1.001/2^12*D.amp i 0 v) := by
  obtain ⟨c,c1,c2⟩ := mom_at hD hF dt hG hT i hV 0 (by norm_num)
  obtain ⟨d,d1,d2⟩ := mom_at hD hF dt hG hT i hV 20 (by norm_num)
  obtain ⟨f,hf,hS⟩ := hV.size
  obtain ⟨c3,c4⟩ := c2 v hv
  have d3 := (d2 v hv).1
  have e1 := PanPlan.A.Is.low_le c1 hv (lt_of_lt_of_le (by norm_num) hS.bot)
  have e2 := (le_abs_self _).trans (PanPlan.A.Is.le_nrm d1 hv)
  have b : (58028439341502200385896448:ℝ) ≤ low ((As.getD i.val []).getD 0 0) := by exact_mod_cast hS.bot
  have t := hS.tail
  generalize low ((As.getD i.val []).getD 0 0) = lo at *
  generalize nrm ((As.getD i.val []).getD 20 0) = hi at *
  have b1 : (3:ℝ)/2^20 ≤ lo/2^104 := le_trans (by norm_num) (div_le_div_of_nonneg_right b (by positivity))
  have m0 : momErr' 0 = 4/2^80 := by norm_num [momErr']
  have m1 : momErr' 20 = 12/2^61 := by norm_num [momErr']
  rw [m0] at c3; rw [m1] at d3
  have k1 := abs_le.mp c3; have k2 := abs_le.mp d3
  have t1 : (hi:ℝ)/2^104*24 ≤ lo/2^104 := by
    have : hi*24 ≤ lo := by
      split_ifs at t
      · exact t
      · exact (Nat.mul_le_mul_left _ (by norm_num)).trans t
    have : (hi:ℝ)*24 ≤ lo := by exact_mod_cast this
    rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right this (by positivity)
  have low0 : 0.187/2^16 ≤ D.amp i 0 v := by norm_num at b1 k1 ⊢; linarith [k1.1]
  refine ⟨low0,c4,?_,fun hE => ?_⟩
  · generalize (hi:ℝ)/2^104 = h at *
    generalize (lo:ℝ)/2^104 = l at *
    norm_num at b1 k1 k2 low0 ⊢; linarith [k1.1,k2.2]
  · have hf : ¬f = true := fun h => hE (hf h)
    rw [if_neg hf] at t
    have t2 : (hi:ℝ)/2^104*2^12 ≤ (lo:ℝ)/2^104 := by
      have : (hi:ℝ)*2^12 ≤ lo := by exact_mod_cast t
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right this (by positivity)
    generalize (hi:ℝ)/2^104 = h at *
    generalize (lo:ℝ)/2^104 = l at *
    norm_num at b1 k1 k2 low0 t2 ⊢; linarith [k1.1,k2.2]

/-- **Lane A**, with the errors `momErr'` -/
def CellLayer' : Prop := ∀ {m : ℕ} (D : Desc m) (g : Gd) (p : Pd) (As : List (List ℕ)), D.Good → Fits D g p →
  Pan.gate p As = true → Pan.cellsT g p As = true → (∃ shift Ts ps Ds V, Front D p shift Ts ps Ds V) ∧ Mom' D As ∧ Sizes D
theorem cell_layer : CellLayer' := by
  intro m D g p As hD hF hG hT
  obtain ⟨shift,Ts,dt⟩ := data hD hF hG
  choose V hV using v_at hD hF dt hG
  refine ⟨⟨shift,Ts,_,_,V,front hD hF dt hV⟩,⟨?_,fun i => ?_⟩,⟨fun i z v hz hv => (hV i).le z v hz hv,fun i v hv => ?_,fun i v hv => ?_⟩⟩
  · obtain ⟨-,h2⟩ := cells_get hF (0:Fin (m+1))
    rw [← h2]; exact (dt.gate.2 0 (by omega) ⟨0,0,0⟩ As hG).1
  · obtain ⟨f,-,hS⟩ := (hV i).size
    refine ⟨hS.len,fun n hn => ?_⟩
    obtain ⟨c,c1,c2⟩ := mom_at hD hF dt hG hT i (hV i) n (by omega)
    exact c1.has fun v hv => (c2 v hv).1
  · have h := sizes_at hD hF dt hG hT i (hV i) hv; exact ⟨h.1,h.2.1⟩
  · have h := sizes_at hD hF dt hG hT i (hV i) hv; exact h.2.2
end PanPlan.A
end
