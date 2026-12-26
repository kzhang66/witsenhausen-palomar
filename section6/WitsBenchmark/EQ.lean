/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.EN
public import WitsBenchmark.EP

@[expose] public section

set_option maxHeartbeats 4000000
set_option autoImplicit false
/-! Endpoint matrix, part 7: the program of one cell is correct. -/
open Finset
namespace Wits.Gaussian.V14.Red.EP
open B3
theorem bnd_spec {Q : Nat → Prop} {n : Nat} {k : Nat → Nat} (h : Q (k n)) : Q (bnd n k) := by rwa [bnd_eq]
/-- the full information on a forced ball -/
theorem fz_all {Q : Nat → Prop} {b : B3} {k : B3 → Nat}
    (hk : ∀ b' : B3, b'.c = b.c → b'.r = b.r → (b'.p:ℝ)+b'.n = |b.c| → Q (k b')) : Q (fz b k) := by
  rw [fz_eq]; exact hk _ (nrm_c b) rfl (nrm_abs b)
theorem fz_spec {Q : Nat → Prop} {b : B3} {x : ℝ} {k : B3 → Nat} (h : b.Holds x) (hk : ∀ b' : B3, b'.Holds x → Q (k b')) : Q (fz b k) := by
  rw [fz_eq]; exact hk _ h.nrm
theorem mag_ok {b : B3} {x : ℝ} (h : b.Holds x) : |x| *S ≤ mag b := by
  have := h.size; unfold mag; push_cast [Nat.add_eq]; exact this
theorem rel_ok {V E P : ℝ} {v e ep : ℕ} (hV : 0 ≤ V) (hE : 0 ≤ E) (h₁ : V*S ≤ v) (h₂ : E*S ≤ e) (h₃ : P*S ≤ ep) (h₄ : ep < S) :
    V*E/(1-P)*S ≤ rel v e ep := by
  have hS := S_pos
  have h₅ := (div_le' (Nat.mul v e) (Nat.sub S ep) (Nat.sub_pos_of_lt h₄)).2
  have h₆ : ((Nat.sub S ep : ℕ):ℝ) = (S:ℝ)-ep := Nat.cast_sub h₄.le
  have h₇ : (ep:ℝ) < S := by exact_mod_cast h₄
  rw [h₆] at h₅
  unfold rel
  set R := Nat.div (Nat.mul v e) (Nat.sub S ep)
  push_cast [Nat.add_eq,Nat.mul_eq] at h₅ ⊢
  have hP : (S:ℝ)-ep ≤ (1-P)*S := by linarith
  have hP' : 0 < 1-P := by
    by_contra h; push_neg at h; nlinarith
  rw [div_mul_eq_mul_div,div_le_iff₀ hP']
  have h₈ : V*S*(E*S) ≤ (v:ℝ)*e := mul_le_mul h₁ h₂ (by positivity) (Nat.cast_nonneg _)
  have h₉ : (0:ℝ) ≤ (R:ℝ)+1 := by positivity
  have : V*E*S*S ≤ ((R:ℝ)+1)*(1-P)*S := by nlinarith [mul_le_mul_of_nonneg_left hP h₉]
  exact le_of_mul_le_mul_right this hS
theorem et_ok {σ x : ℝ} {sg m : ℕ} (hs : σ*S = sg) (hx : |x| = m/125) : (eta σ x+5/10^6)*S ≤ etN sg m := by
  have h₁ := (div_le' (Nat.mul (Nat.mul sg 102) (Nat.add (Nat.mul 16 m) 275)) 200000 (by norm_num)).2
  have h₂ := (div_le' (Nat.mul (Nat.pow m 7) 21426371106959261696) 6700000000000000000000000000000 (by norm_num)).2
  unfold etN eta etaR
  set A := Nat.div (Nat.mul (Nat.mul sg 102) (Nat.add (Nat.mul 16 m) 275)) 200000
  set B := Nat.div (Nat.mul (Nat.pow m 7) 21426371106959261696) 6700000000000000000000000000000
  simp only [Nat.add_eq,Nat.mul_eq,Nat.pow_eq] at h₁ h₂ ⊢
  push_cast at h₁ h₂ ⊢
  rw [hx,show (1.02*(σ*((m:ℝ)/125+0.1375))+((m:ℝ)/125*0.1375)^7/670+1/10^6+5/10^6)*(S:ℝ) =
    1.02*((σ*S)*((m:ℝ)/125+0.1375))+((m:ℝ)/125*0.1375)^7/670*S+6/10^6*S by ring,hs]
  have e : ((m:ℝ)/125*0.1375)^7/670*S = (m:ℝ)^7*21426371106959261696/6700000000000000000000000000000 := by
    rw [show (S:ℝ) = 1099511627776 by norm_num [S]]; ring
  rw [e,show (S:ℝ) = 1099511627776 by norm_num [S]]
  have h₃ : (m:ℝ)^7*21426371106959261696/6700000000000000000000000000000 ≤ B+1 := by rw [div_le_iff₀ (by norm_num)]; linarith
  have h₄ : 1.02*((sg:ℝ)*((m:ℝ)/125+0.1375)) ≤ A+1 := by nlinarith
  linarith
theorem ep_ok {σ x : ℝ} {et : ℕ} (h : (eta σ x+5/10^6)*S ≤ et) : eps σ x*S ≤ epN et := by
  have h₁ := (div_le' et 200 (by norm_num)).2
  unfold epN eps
  set A := Nat.div et 200
  simp only [Nat.add_eq]
  push_cast at h₁ ⊢
  have hS : (S:ℝ) = 1099511627776 := by norm_num [S]
  rw [hS] at h ⊢
  nlinarith
noncomputable section
/-- edge factor -/
def kap (x t : ℝ) : ℝ := cc t*Ex (x*t)
/-- the constants of a cell, seen from one side -/
structure CDok (μ d : Fin 13 → Fin 48 → ℝ) (σ eL eR : ℝ) (D : CD) (c : Fin 13) (s : ℝ) : Prop where
  q : ∀ m ≤ 1100, (poly D.pp D.pn m).Holds (Po μ d c (s*(m/125)) 0)
  a : ∀ m ≤ 1100, (poly D.ap D.an m).Holds (Po μ d c (s*(m/125)) 1)
  b : ∀ m ≤ 1100, (poly D.bp D.bn m).Holds (Po μ d c (s*(m/125)) 2)
  l : ∀ m ≤ 1100, (poly D.lp D.ln m).Holds (kap (s*(m/125)) eL)
  r : ∀ m ≤ 1100, (poly D.rp D.rn m).Holds (kap (s*(m/125)) eR)
  sg : σ*S = D.sg
  el : eL*S = (D.elp:ℝ)-D.eln
  er : eR*S = (D.erp:ℝ)-D.ern
  s : (D.neg = true ∧ s = -1) ∨ (D.neg = false ∧ s = 1)
  dl : |eL|+σ ≤ 0.1375
  dr : |eR|+σ ≤ 0.1375
theorem CDok.x {μ d : Fin 13 → Fin 48 → ℝ} {σ eL eR s : ℝ} {D : CD} {c : Fin 13} (h : CDok μ d σ eL eR D c s) (m : ℕ) :
    |s*((m:ℝ)/125)| = m/125 := by
  have : (0:ℝ) ≤ (m:ℝ)/125 := by positivity
  rcases h.s with h|h <;> rw [h.2] <;> simp [abs_of_nonneg this]
/-- what the program knows about one cell at one node -/
structure CVok (m u : Fin 13 → Fin 48 → ℝ) (C M : Fin 13 → ℝ) (y : ℝ) (c : Fin 13) (σ eL eR x P : ℝ) (v : CV) : Prop where
  q : v.q.Holds P
  q0 : v.q.n = 0
  q1 : v.q.r < v.q.p
  A : v.A.Holds (Am m u C y c)
  B : v.B.Holds (Bm m u C y c)
  gl : ∀ t, |t-C c-eL| ≤ σ → v.gl.Holds (gg (y-t)*M c/Wt m u y c)
  gr : ∀ t, |t-C c-eR| ≤ σ → v.gr.Holds (gg (y-t)*M c/Wt m u y c)
  l : kap x eL*S ≤ v.l ∧ (v.l:ℝ) ≤ kap x eL*S+6
  r : kap x eR*S ≤ v.r ∧ (v.r:ℝ) ≤ kap x eR*S+6
  et : (eta σ x+5/10^6)*S ≤ v.et
  ep : eps σ x*S ≤ v.ep
  ep1 : v.ep < S
  ete : v.et ≤ v.ep
theorem okc_iff {v : CV} (h : okc v = 0) : v.q.n = 0 ∧ 4 ≤ v.q.p ∧ v.ep < S := by
  unfold okc okq at h
  simp only [Nat.add_eq,Nat.sub_eq] at h
  omega
theorem kap_low {x t : ℝ} (hx : |x| ≤ 8.85) (ht : |t| ≤ 0.1375) : 0.26 ≤ kap x t := by
  have h₁ := (Ex_rel (z:=x*t) (Z:=8.85*0.1375) (by rw [abs_mul]; gcongr) (by norm_num)).1
  have h₂ := (cc_rel ht).1
  unfold kap; nlinarith
theorem edge_num {k : ℝ} (hk : 0.26 ≤ k) {b b' : B3} (h : b.Holds k) (h₁ : b'.c = b.c) (h₂ : b.r = 3) (h₃ : (b'.p:ℝ)+b'.n = |b.c|) :
    k*S ≤ (Nat.add b'.p 3 : ℕ) ∧ ((Nat.add b'.p 3 : ℕ):ℝ) ≤ k*S+6 := by
  unfold Holds at h
  rw [h₂] at h
  have h₄ := abs_le.mp h
  have hS : (S:ℝ) = 1099511627776 := by norm_num [S]
  push_cast [Nat.add_eq] at h₄ ⊢
  have hc : 0 < b.c := by nlinarith [h₄.2]
  rw [abs_of_pos hc] at h₃
  unfold B3.c at h₁ hc h₄ h₃
  have : (b'.n:ℝ) = 0 := by linarith
  constructor <;> linarith [h₄.1,h₄.2]
theorem cellK_spec {Q : Nat → Prop} {m u μ d : Fin 13 → Fin 48 → ℝ} {C M σ : Fin 13 → ℝ} {y eL eR s : ℝ} {D : CD} {c : Fin 13} {n : ℕ}
    {k : CV → Nat} (h : Src m u μ d C M σ) (hD : CDok μ d (σ c) eL eR D c s) (hn : n ≤ 1100) (hy : y = C c+s*(n/125))
    (hk : ∀ v, (okc v = 0 → CVok m u C M y c (σ c) eL eR (s*(n/125)) (Po μ d c (s*(n/125)) 0) v) → Q (k v)) : Q (cellK D n k) := by
  have hS := S_pos
  have hSn : (S:ℝ) = 1099511627776 := by norm_num [S]
  have hx := hD.x n
  have hx' : |s*((n:ℝ)/125)| ≤ 8.85 := by
    rw [hx]; have : (n:ℝ) ≤ 1100 := by exact_mod_cast hn
    linarith
  have hs0 := h.s0 c
  have hl := kap_low hx' (by linarith [hD.dl] : |eL| ≤ 0.1375)
  have hr := kap_low hx' (by linarith [hD.dr] : |eR| ≤ 0.1375)
  obtain ⟨hP,-,hA,hB⟩ := cell_real h c hx' hy
  have hEL := fun t ht => edge_real h c hx' hy (t:=t) ht hD.dl
  have hER := fun t ht => edge_real h c hx' hy (t:=t) ht hD.dr
  have hη := eta_pos hs0 (s*((n:ℝ)/125))
  have hε : 0 ≤ eps (σ c) (s*((n:ℝ)/125)) := by unfold eps; linarith
  have het := et_ok hD.sg hx
  have hep := ep_ok het
  have hqa := hD.a n hn; have hqb := hD.b n hn; have hql := hD.l n hn; have hqr := hD.r n hn; have hqq := hD.q n hn
  set x := s*((n:ℝ)/125)
  unfold cellK
  apply bnd_spec; apply bnd_spec
  generalize etN D.sg n = et at het hep ⊢
  have hete : et ≤ epN et := by unfold epN; simp only [Nat.add_eq]; omega
  generalize epN et = ep at hep hete ⊢
  apply fz_all; intro q hq₁ hq₂ hq₃
  have hq : q.Holds (Po μ d c x 0) := by unfold Holds at hqq ⊢; rwa [hq₁,hq₂]
  have hq4 : q.r = 3 := hq₂
  have hηS : eta (σ c) x*S ≤ et := by nlinarith
  -- divisions make sense only when the checks hold
  have hdiv {a : B3} {z : ℝ} (ha : a.Holds z) (h₀ : q.n = 0 ∧ 4 ≤ q.p) : (div3 a q).Holds (z/Po μ d c x 0) :=
    ha.div hq h₀.1 (by omega)
  unfold cellK1
  apply fz_all; intro a ha₁ ha₂ _
  apply fz_all; intro A hA₁ hA₂ _
  have hAA : (q.n = 0 ∧ 4 ≤ q.p) → ep < S → A.Holds (Am m u C y c) := by
    intro h₀ h₁
    have ha : a.Holds (Po μ d c x 1/Po μ d c x 0) := by have := hdiv hqa h₀; unfold Holds at this ⊢; rwa [ha₁,ha₂]
    have h₂ := mag_ok ha
    have h₃ : (wid a (Nat.add D.sg (rel (Nat.add dN (mag a)) ep ep))).Holds (Am m u C y c) := by
      apply ha.wid
      refine (mul_le_mul_of_nonneg_right hA hS.le).trans ?_
      have h₄ := rel_ok (v:=Nat.add dN (mag a)) (V:=0.1375+|Po μ d c x 1/Po μ d c x 0|) (by positivity) hε
        (by push_cast [Nat.add_eq]; rw [add_mul]; refine add_le_add ?_ h₂; rw [hSn]; norm_num [dN]) hep hep h₁
      push_cast [Nat.add_eq]
      rw [add_mul,hD.sg,mul_comm (eps (σ c) x)]
      exact add_le_add le_rfl h₄
    unfold Holds at h₃ ⊢; rwa [hA₁,hA₂]
  unfold cellK2
  apply fz_all; intro b hb₁ hb₂ _
  apply fz_all; intro B hB₁ hB₂ _
  have hBB : (q.n = 0 ∧ 4 ≤ q.p) → ep < S → B.Holds (Bm m u C y c) := by
    intro h₀ h₁
    have hb : b.Holds (Po μ d c x 2/Po μ d c x 0) := by have := hdiv hqb h₀; unfold Holds at this ⊢; rwa [hb₁,hb₂]
    have h₃ : (wid b (Nat.add (Nat.add (Nat.div (Nat.mul 11 D.sg) 40) 1) (rel d2N ep ep))).Holds (Bm m u C y c) := by
      apply hb.wid
      refine (mul_le_mul_of_nonneg_right hB hS.le).trans ?_
      have h₄ := rel_ok (v:=d2N) (V:=0.1375^2) (by positivity) hε (by rw [hSn]; norm_num [d2N]) hep hep h₁
      have h₅ := (div_le' (Nat.mul 11 D.sg) 40 (by norm_num)).2
      push_cast [Nat.add_eq,Nat.mul_eq] at h₅ ⊢
      rw [add_mul,mul_comm (eps (σ c) x)]
      refine add_le_add ?_ h₄
      rw [mul_assoc,hD.sg]
      linarith
    unfold Holds at h₃ ⊢; rwa [hB₁,hB₂]
  have hedge {eT : ℝ} (heT : 0.26 ≤ kap x eT) (hET : ∀ t, |t-C c-eT| ≤ σ c → |gg (y-t)*M c/Wt m u y c-cc eT*Ex (x*eT)/Po μ d c x 0| ≤
      cc eT*Ex (x*eT)/Po μ d c x 0*(eta (σ c) x+eps (σ c) x)/(1-eps (σ c) x)) {g : B3} (hg : (q.n = 0 ∧ 4 ≤ q.p) → g.Holds (kap x eT/Po μ d c x 0)) {G : B3}
      (hG₁ : G.c = (wid g (rel (mag g) (Nat.add et ep) ep)).c) (hG₂ : G.r = (wid g (rel (mag g) (Nat.add et ep) ep)).r) :
      (q.n = 0 ∧ 4 ≤ q.p) → ep < S → ∀ t, |t-C c-eT| ≤ σ c → G.Holds (gg (y-t)*M c/Wt m u y c) := by
    intro h₀ h₁ t ht
    have hg' := hg h₀
    have h₃ : (wid g (rel (mag g) (Nat.add et ep) ep)).Holds (gg (y-t)*M c/Wt m u y c) := by
      apply hg'.wid
      refine (mul_le_mul_of_nonneg_right (hET t ht) hS.le).trans ?_
      have hpos : 0 ≤ kap x eT/Po μ d c x 0 := by positivity
      exact rel_ok (v:=mag g) (V:=kap x eT/Po μ d c x 0) hpos (by positivity) (by have := mag_ok hg'; rwa [abs_of_nonneg hpos] at this)
        (by push_cast [Nat.add_eq]; rw [add_mul]; exact add_le_add hηS hep) hep h₁
    unfold Holds at h₃ ⊢; rwa [hG₁,hG₂]
  unfold cellK3
  apply fz_all; intro l hl₁ hl₂ hl₃
  have hll : l.Holds (kap x eL) := by unfold Holds at hql ⊢; rwa [hl₁,hl₂]
  apply fz_all; intro g hg₁ hg₂ _
  apply fz_all; intro gl hgl₁ hgl₂ _
  have hgl := hedge hl hEL (g:=g) (fun h₀ => by have := hdiv hll h₀; unfold Holds at this ⊢; rwa [hg₁,hg₂]) hgl₁ hgl₂
  apply bnd_spec
  unfold cellK4
  apply fz_all; intro r hr₁ hr₂ hr₃
  have hrr : r.Holds (kap x eR) := by unfold Holds at hqr ⊢; rwa [hr₁,hr₂]
  apply fz_all; intro g' hg'₁ hg'₂ _
  apply fz_all; intro gr hgr₁ hgr₂ _
  have hgr := hedge hr hER (g:=g') (fun h₀ => by have := hdiv hrr h₀; unfold Holds at this ⊢; rwa [hg'₁,hg'₂]) hgr₁ hgr₂
  apply bnd_spec
  apply hk
  intro ho
  obtain ⟨o₁,o₂,o₃⟩ := okc_iff ho
  exact ⟨hq,o₁,by change q.r < q.p; change 4 ≤ q.p at o₂; omega,hAA ⟨o₁,o₂⟩ o₃,hBB ⟨o₁,o₂⟩ o₃,hgl ⟨o₁,o₂⟩ o₃,hgr ⟨o₁,o₂⟩ o₃,
    edge_num hl hql hl₁ rfl hl₃,edge_num hr hqr hr₁ rfl hr₃,het,hep,o₃,hete⟩
end
end Wits.Gaussian.V14.Red.EP
