/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.N17T

@[expose] public section

/-! Fast E.17: soundness of the run of a plan. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Fast
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Wits.Gaussian.V14.Staircase.Central77
open Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
open Col (seqN seqN_eq BT colV claim)
open Risk (RT)
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
variable {G : Book} {TT : ℝ → ℝ} {a p q κ : ℝ} {C : FN} {W : WN} {x : Env} {c₁ c₂ : ℕ} {g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂ : ℕ}
variable {g₁' g₂' o₁' o₂' d₁' d₂' e₁' e₂' L₁' L₂' R₁' R₂' : ℕ}

theorem Iv.mono (h : Iv C g₁ L₁ L₂ R₁ R₂) (h₁ : g₁ ≤ g₁') (h₂ : L₁ ≤ L₁') (h₃ : L₂' ≤ L₂) (h₄ : R₁ ≤ R₁') (h₅ : R₂' ≤ R₂) :
    Iv C g₁' L₁' L₂' R₁' R₂' := ⟨h.g.trans h₁,h.l₁.trans h₂,h₃.trans h.l₂,h.r₁.trans h₄,h₅.trans h.r₂⟩
theorem mx_ok {a b : ℕ} {y : ℝ} (h₁ : rn a ≤ y) (h₂ : rn b ≤ y) : rn (Nat.add a (Nat.sub b a)) ≤ y := by
  change rn (a+(b-a)) ≤ y
  rw [nmax,rn_max];exact max_le h₁ h₂
theorem mn_ok {a b : ℕ} {y : ℝ} (h₁ : y ≤ rn a) (h₂ : y ≤ rn b) : y ≤ rn (Nat.sub a (Nat.sub a b)) := by
  change y ≤ rn (a-(a-b))
  rw [nmin,rn_min];exact le_min h₁ h₂
theorem mx_le (a b : ℕ) : a ≤ Nat.add a (Nat.sub b a) := Nat.le_add_right _ _
theorem mn_le (a b : ℕ) : Nat.sub a (Nat.sub a b) ≤ a := Nat.sub_le _ _
theorem c36 : rn 68719476736 = 32.768 := by norm_num [rn]

/-- What a continuation has to be told. -/
def Cont (C : FN) (y : Cut) (k : St) (Q : Prop) : Prop := ∀ g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂ : ℕ,
  Hs y g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂ → Iv C g₁ L₁ L₂ R₁ R₂ → k g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂ = true → Q
/-- What is known about the neighbours. -/
structure Nb (C : FN) (y : Cut) : Prop where
  law : Law y
  l₁ : y.dl+rn C.l₁ ≤ y.L
  l₂ : y.L ≤ y.dl+rn C.l₂
  r₁ : y.dr+rn C.r₁ ≤ y.R
  r₂ : y.R ≤ y.dr+rn C.r₂
theorem Nb.of (f : FB C x c₁ c₂) {s : Spot G TT a p q} (kn : Known s x.k) : Nb C (stats TT a p q) := by
  have hl := Sweep.law TT a p q
  have e : (stats TT a p q).dl+(stats TT (leftN s.ht a) a p).dr = (stats TT a p q).L := by
    simp only [stats,Outer.Ranking.atCut];ring
  have e' : (stats TT a p q).dr+(stats TT p q (rightN s.ht q)).dl = (stats TT a p q).R := by
    simp only [stats,Outer.Ranking.atCut];ring
  obtain ⟨k₁,k₂⟩ := kn.prev
  obtain ⟨k₃,k₄⟩ := kn.next
  change rd x.k.l.lo ≤ _ at k₁
  change _ ≤ rd x.k.l.hi at k₂
  change rd x.k.r.lo ≤ _ at k₃
  change _ ≤ rd x.k.r.hi at k₄
  rw [f.l₁,rn_rd] at k₁
  rw [f.l₂,rn_rd] at k₂
  rw [f.r₁,rn_rd] at k₃
  rw [f.r₂,rn_rd] at k₄
  exact ⟨hl,by linarith only [e,k₁],by linarith only [e,k₂],by linarith only [e',k₃],by linarith only [e',k₄]⟩

theorem td_gen {y : Cut} (nb : Nb C y) {k : St} (h : Hs y g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂)
    (ht : td C k g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂ = true) : ∃ g₁' g₂' o₁' o₂' d₁' d₂' e₁' e₂' L₁' L₂' R₁' R₂' : ℕ,
      Hs y g₁' g₂' o₁' o₂' d₁' d₂' e₁' e₂' L₁' L₂' R₁' R₂' ∧ (g₁ ≤ g₁' ∧ L₁ ≤ L₁' ∧ L₂' ≤ L₂ ∧ R₁ ≤ R₁' ∧ R₂' ≤ R₂) ∧
        k g₁' g₂' o₁' o₂' d₁' d₂' e₁' e₂' L₁' L₂' R₁' R₂' = true := by
  have k₁ := nb.law.left
  have k₂ := nb.law.right
  have hO : 0 ≤ y.e+32.768 := (rn_nn _).trans h.o₁
  have hD : 0 ≤ y.dl := (rn_nn _).trans h.d₁
  have hE : 0 ≤ y.dr := (rn_nn _).trans h.e₁
  -- gap
  have g₁' : rn (Nat.add g₁ (Nat.sub (Nat.add d₁ e₁) g₁)) ≤ y.g := mx_ok h.g₁ (by
    change rn (d₁+e₁) ≤ _;rw [rn_add];linarith only [h.d₁,h.e₁,k₁,k₂])
  have g₂' : y.g ≤ rn (Nat.sub g₂ (Nat.sub g₂ (Nat.add d₂ e₂))) := mn_ok h.g₂ (by
    change _ ≤ rn (d₂+e₂);rw [rn_add];linarith only [h.d₂,h.e₂,k₁,k₂])
  -- offset
  have hd₁ := rn_half_dn g₁
  have hu₂ := rn_half_up g₂
  have o₁' := mx_ok (mx_ok h.o₁ (show rn (d₁+68719476736-(g₂+1)/2) ≤ y.e+32.768 from rn_sub_le (by
      rw [rn_add,c36];linarith only [h.d₁,h.g₂,hu₂,k₁]) hO))
    (show rn (g₁/2+68719476736-e₂) ≤ y.e+32.768 from rn_sub_le (by rw [rn_add,c36];linarith only [h.e₂,h.g₁,hd₁,k₂]) hO)
  have o₂' := mn_ok (mn_ok h.o₂ (show y.e+32.768 ≤ rn (d₂+68719476736-g₁/2) from le_trans (by
      rw [rn_add,c36];linarith only [h.d₂,h.g₁,hd₁,k₁]) (rn_sub_ge _ _)))
    (show y.e+32.768 ≤ rn ((g₂+1)/2+68719476736-e₁) from le_trans (by rw [rn_add,c36];linarith only [h.e₁,h.g₂,hu₂,k₂]) (rn_sub_ge _ _))
  have m₁ := mx_le g₁ (Nat.add d₁ e₁)
  unfold td at ht
  revert g₁' g₂' o₁' o₂' m₁ ht
  change _ → _ → _ → rn (Nat.add (Nat.add o₁ (Nat.sub (Nat.sub (Nat.add d₁ 68719476736) (Nat.div (Nat.succ g₂) 2)) o₁))
    (Nat.sub (Nat.sub (Nat.add (Nat.div g₁ 2) 68719476736) e₂) (Nat.add o₁ (Nat.sub (Nat.sub (Nat.add d₁ 68719476736) (Nat.div (Nat.succ g₂) 2)) o₁)))) ≤ _ →
    _ ≤ rn (Nat.sub (Nat.sub o₂ (Nat.sub o₂ (Nat.sub (Nat.add d₂ 68719476736) (Nat.div g₁ 2)))) (Nat.sub (Nat.sub o₂ (Nat.sub o₂ (Nat.sub (Nat.add d₂ 68719476736) (Nat.div g₁ 2))))
      (Nat.sub (Nat.add (Nat.div (Nat.succ g₂) 2) 68719476736) e₁))) → _ → _
  clear hd₁ hu₂
  generalize Nat.add g₁ (Nat.sub (Nat.add d₁ e₁) g₁) = G₁
  generalize Nat.sub g₂ (Nat.sub g₂ (Nat.add d₂ e₂)) = G₂
  generalize Nat.add (Nat.add o₁ (Nat.sub (Nat.sub (Nat.add d₁ 68719476736) (Nat.div (Nat.succ g₂) 2)) o₁))
    (Nat.sub (Nat.sub (Nat.add (Nat.div g₁ 2) 68719476736) e₂) (Nat.add o₁ (Nat.sub (Nat.sub (Nat.add d₁ 68719476736) (Nat.div (Nat.succ g₂) 2)) o₁))) = O₁
  generalize Nat.sub (Nat.sub o₂ (Nat.sub o₂ (Nat.sub (Nat.add d₂ 68719476736) (Nat.div g₁ 2)))) (Nat.sub (Nat.sub o₂ (Nat.sub o₂ (Nat.sub (Nat.add d₂ 68719476736) (Nat.div g₁ 2))))
      (Nat.sub (Nat.add (Nat.div (Nat.succ g₂) 2) 68719476736) e₁)) = O₂
  intro ht hg₁ hg₂ ho₁ ho₂ m₁
  have hd₁ := rn_half_dn G₁
  have hu₂ := rn_half_up G₂
  have d₁' := mx_ok h.d₁ (show rn (G₁/2+O₁-68719476736) ≤ y.dl from rn_sub_le (by rw [rn_add,c36];linarith only [hg₁,ho₁,hd₁,k₁]) hD)
  have d₂' := mn_ok h.d₂ (show y.dl ≤ rn ((G₂+1)/2+O₂-68719476736) from le_trans (by rw [rn_add,c36];linarith only [hg₂,ho₂,hu₂,k₁]) (rn_sub_ge _ _))
  have e₁' := mx_ok h.e₁ (show rn (G₁/2+68719476736-O₂) ≤ y.dr from rn_sub_le (by rw [rn_add,c36];linarith only [hg₁,ho₂,hd₁,k₂]) hE)
  have e₂' := mn_ok h.e₂ (show y.dr ≤ rn ((G₂+1)/2+68719476736-O₁) from le_trans (by rw [rn_add,c36];linarith only [hg₂,ho₁,hu₂,k₂]) (rn_sub_ge _ _))
  have l₁' := mx_ok h.L₁ (show rn (_+C.l₁) ≤ y.L by rw [rn_add];exact (add_le_add d₁' le_rfl).trans nb.l₁)
  have l₂' := mn_ok h.L₂ (show y.L ≤ rn (_+C.l₂) by rw [rn_add];exact nb.l₂.trans (add_le_add d₂' le_rfl))
  have r₁' := mx_ok h.R₁ (show rn (_+C.r₁) ≤ y.R by rw [rn_add];exact (add_le_add e₁' le_rfl).trans nb.r₁)
  have r₂' := mn_ok h.R₂ (show y.R ≤ rn (_+C.r₂) by rw [rn_add];exact nb.r₂.trans (add_le_add e₂' le_rfl))
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,⟨hg₁,hg₂,ho₁,ho₂,d₁',d₂',e₁',e₂',l₁',l₂',r₁',r₂'⟩,⟨m₁,mx_le _ _,mn_le _ _,mx_le _ _,mn_le _ _⟩,ht⟩
theorem td_ok {y : Cut} (nb : Nb C y) {k : St} {Q : Prop} (hk : Cont C y k Q) : Cont C y (td C k) Q := by
  intro g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂ h iv ht
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,h',⟨m₁,m₂,m₃,m₄,m₅⟩,ht'⟩ := td_gen nb h ht
  exact hk _ _ _ _ _ _ _ _ _ _ _ _ h' (iv.mono m₁ m₂ m₃ m₄ m₅) ht'

/-- The target. -/
def WN.has (W : WN) (y : Cut) : Prop := Hs y W.g₁ W.g₂ W.o₁ W.o₂ W.d₁ W.d₂ W.e₁ W.e₂ W.L₁ W.L₂ W.R₁ W.R₂
theorem rn_le {a b : ℕ} {y : ℝ} (h₁ : rn a ≤ y) (h₂ : y ≤ rn b) : a ≤ b := by
  have := h₁.trans h₂
  rw [←rn_rd,←rn_rd,rd_le_iff] at this
  exact_mod_cast this
theorem bif_true {b : Bool} {c d : Bool} (h : Bool.rec (motive := fun _ => Bool) c d b = true) : b = false ∧ c = true ∨ b = true ∧ d = true := by
  cases b
  · exact .inl ⟨rfl,h⟩
  exact .inr ⟨rfl,h⟩
theorem end_ok {y : Cut} : Cont C y (endN W) (W.has y) := by
  intro g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂ h iv ht
  rcases bif_true ht with ⟨_,h₁⟩|⟨h₁,_⟩
  · exfalso
    have h₂ := Nat.le_of_ble_eq_true h₁
    change 1 ≤ g₁-g₂+(o₁-o₂)+(d₁-d₂+(e₁-e₂))+(L₁-L₂+(R₁-R₂)) at h₂
    have := rn_le h.g₁ h.g₂
    have := rn_le h.o₁ h.o₂
    have := rn_le h.d₁ h.d₂
    have := rn_le h.e₁ h.e₂
    have := rn_le h.L₁ h.L₂
    have := rn_le h.R₁ h.R₂
    omega
  have h₂ := Nat.eq_of_beq_eq_true h₁
  simp only [Nat.add_eq,Nat.sub_eq,Nat.add_eq_zero_iff,Nat.sub_eq_zero_iff_le] at h₂
  obtain ⟨⟨⟨⟨⟨a₁,a₂⟩,a₃,a₄⟩,a₅,a₆⟩,a₇,a₈⟩,⟨b₁,b₂⟩,b₃,b₄⟩ := h₂
  show Hs y W.g₁ W.g₂ W.o₁ W.o₂ W.d₁ W.d₂ W.e₁ W.e₂ W.L₁ W.L₂ W.R₁ W.R₂
  exact ⟨(rn_mono a₁).trans h.g₁,h.g₂.trans (rn_mono a₂),(rn_mono a₃).trans h.o₁,h.o₂.trans (rn_mono a₄),
    (rn_mono a₅).trans h.d₁,h.d₂.trans (rn_mono a₆),(rn_mono a₇).trans h.e₁,h.e₂.trans (rn_mono a₈),
    (rn_mono b₁).trans h.L₁,h.L₂.trans (rn_mono b₂),(rn_mono b₃).trans h.R₁,h.R₂.trans (rn_mono b₄)⟩
theorem cut_ok {y : Cut} (nb : Nb C y) {k : St} {Q : Prop} (hk : Cont C y k Q) : Cont C y (cutL C k) Q := by
  intro g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂ h iv ht
  rcases bif_true ht with ⟨h₁,_⟩|⟨_,h₁⟩
  · rw [Nat.ble_eq_true_of_le (rn_le h.o₁ h.o₂)] at h₁
    exact Bool.noConfusion h₁
  exact td_ok nb hk _ _ _ _ _ _ _ _ _ _ _ _ h iv h₁
theorem two_iff {a b : Bool} (h : two a b = true) : a = true ∧ b = true := by
  rcases bif_true h with ⟨_,h₁⟩|⟨h₁,h₂⟩
  · exact Bool.noConfusion h₁
  exact ⟨h₁,h₂⟩
theorem nG_ok {y : Cut} (nb : Nb C y) {k k' : St} {Q : Prop} (hk : Cont C y k Q) (hk' : Cont C y k' Q) (s : ℕ) : Cont C y (nG C k k' s) Q := by
  intro g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂ h iv ht
  obtain ⟨h₁,h₂⟩ := two_iff ht
  rcases le_total y.g (rn s) with hs|hs
  · exact td_ok nb hk _ _ _ _ _ _ _ _ _ _ _ _ ⟨h.g₁,hs,h.o₁,h.o₂,h.d₁,h.d₂,h.e₁,h.e₂,h.L₁,h.L₂,h.R₁,h.R₂⟩ iv h₁
  exact td_ok nb hk' _ _ _ _ _ _ _ _ _ _ _ _ ⟨mx_ok h.g₁ hs,h.g₂,h.o₁,h.o₂,h.d₁,h.d₂,h.e₁,h.e₂,h.L₁,h.L₂,h.R₁,h.R₂⟩
    (iv.mono (mx_le _ _) le_rfl le_rfl le_rfl le_rfl) h₂
theorem nO_ok {y : Cut} (nb : Nb C y) {k k' : St} {Q : Prop} (hk : Cont C y k Q) (hk' : Cont C y k' Q) (s : ℕ) : Cont C y (nO C k k' s) Q := by
  intro g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂ h iv ht
  obtain ⟨h₁,h₂⟩ := two_iff ht
  rcases le_total (y.e+32.768) (rn s) with hs|hs
  · exact td_ok nb hk _ _ _ _ _ _ _ _ _ _ _ _ ⟨h.g₁,h.g₂,h.o₁,hs,h.d₁,h.d₂,h.e₁,h.e₂,h.L₁,h.L₂,h.R₁,h.R₂⟩ iv h₁
  exact td_ok nb hk' _ _ _ _ _ _ _ _ _ _ _ _ ⟨h.g₁,h.g₂,hs,h.o₂,h.d₁,h.d₂,h.e₁,h.e₂,h.L₁,h.L₂,h.R₁,h.R₂⟩ iv h₂

variable {H L : ℕ → RT} {s : Spot G TT a p q}
theorem nd_ok (S : Sit' C x c₁ c₂ κ H L s) {ih : ℕ → St} {Q : Prop} (hW : W.has (stats TT a p q) → Q)
    (hk : ∀ i, Cont C (stats TT a p q) (ih i) Q) (i v : ℕ) : Cont C (stats TT a p q) (nd C W ih i v) Q := by
  have nb : Nb C (stats TT a p q) := Nb.of S.f S.kn
  intro g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂ h iv ht
  unfold nd at ht
  generalize Nat.land v 7 = m at ht
  match m,ht with
  | 0,ht => exact hW (end_ok (C:=C) _ _ _ _ _ _ _ _ _ _ _ _ h iv ht)
  | 1,ht => exact nG_ok nb (hk _) (hk _) _ _ _ _ _ _ _ _ _ _ _ _ _ h iv ht
  | 2,ht => exact nO_ok nb (hk _) (hk _) _ _ _ _ _ _ _ _ _ _ _ _ _ h iv ht
  | 3,ht => exact cut_ok nb (hk _) _ _ _ _ _ _ _ _ _ _ _ _ {h with o₂ := lo_ok S.toSit iv h v} iv ht
  | 4,ht => exact cut_ok nb (hk _) _ _ _ _ _ _ _ _ _ _ _ _ {h with o₁ := hi_ok S.toSit iv h v} iv ht
  | 5,ht => exact cut_ok nb (hk _) _ _ _ _ _ _ _ _ _ _ _ _ {h with o₁ := ta_ok S iv h v} iv ht
  | n+6,ht => exact cut_ok nb (hk _) _ _ _ _ _ _ _ _ _ _ _ _ {h with o₂ := tb_ok S iv h v} iv ht
theorem runN_ok (S : Sit' C x c₁ c₂ κ H L s) : ∀ n i, Cont C (stats TT a p q) (runN C W n i) (W.has (stats TT a p q))
  | 0,_ => fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => Bool.noConfusion h
  | n+1,i => by
    intro g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂ h iv ht
    change seqN (Nat.land (Nat.shiftRight C.P (Nat.mul 80 i)) 1208925819614629174706175) (fun v =>
      nd C W (runN C W n) (Nat.succ i) v g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂) = true at ht
    rw [seqN_eq] at ht
    exact nd_ok S id (runN_ok S n) _ _ _ _ _ _ _ _ _ _ _ _ _ _ h iv ht
/-- The plan proves the target. -/
theorem root_ok (S : Sit' C x c₁ c₂ κ H L s) {n : ℕ} (h : Hs (stats TT a p q) g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂)
    (ht : root C W n g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂ = true) : W.has (stats TT a p q) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,h',_,ht'⟩ := td_gen (Nb.of S.f S.kn) h ht
  rcases bif_true ht' with ⟨_,h₁⟩|⟨h₁,h₂⟩
  · exact Bool.noConfusion h₁
  have h₃ := Nat.eq_of_beq_eq_true h₁
  refine runN_ok S n 0 _ _ _ _ _ _ _ _ _ _ _ _ h' ?_ h₂
  simp only [Nat.add_eq,Nat.sub_eq] at h₃
  constructor <;> omega
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Fast
