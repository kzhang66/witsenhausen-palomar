module
public import WitsBounds.Z5CpNode
@[expose] public section
/- Kaiqing Zhang, AI-assisted. Kernel program for one page of scatter charges.
   Gap lists are walked as a tree. Observation cells above the reach of a new
   gap are shared with the shorter list. -/
namespace ContactsV3.Row.Compact5
open Four.Row

abbrev Blk := Nat → Nat → Nat

inductive SStk where
  | nil : SStk
  | push (q B M acc k dep : Nat) (ps : List Nat) (fs : List Blk) (s : SStk) : SStk

/-- add `n` more blocks of eight cells, from the right -/
noncomputable def adv (B M : Nat) (K : List Blk → Nat → Bool) (n : Nat) : List Blk → Nat → Bool :=
  Nat.rec (motive := fun _ => List Blk → Nat → Bool) K
    (fun _ ih fs acc => List.rec (motive := fun _ => Bool) false
      (fun f r _ => ih r (Nat.add (f B M) acc)) fs) n

noncomputable def pushStep (obs gap k q B M acc dep : Nat) (ps : List Nat) (fs : List Blk)
    (s : SStk) (go : SStk → Bool) : Bool :=
  andB (Nat.ble 165 (Nat.add (Nat.mul 8 k) (Nat.mul gap obs)))
  (andB (Nat.blt dep 16)
  (andB (Nat.blt gap 255)
  (List.rec (motive := fun _ => Bool) false
    (fun w r _ =>
      (fun X => go (.push (Nat.add q (Nat.mul (Nat.succ gap) (Nat.pow 256 dep))) (Nat.add X B)
          (Nat.add (Nat.mul gap X) M) acc k (Nat.succ dep) r fs (.push q B M acc k dep ps fs s)))
        (Nat.shiftRight w (Nat.mul 96 (Nat.mul gap obs)))) ps)))

noncomputable def emitStep (mul q acc dep rp rv : Nat) (go : Bool) : Bool :=
  andB (Nat.beq rp q)
  (andB (Nat.ble (Nat.mul rv 0x100000000000000) (Nat.mul acc mul))
  (andB (Nat.ble 1 dep) go))

section
variable (obs mul T N nr : Nat)

noncomputable def sbody (ih : Nat → Nat → SStk → Bool) (t e tk rp rv : Nat) (st : SStk) : Bool :=
  SStk.rec (motive := fun _ => Bool) false
    (fun q B M acc k dep ps fs s _ =>
      adv B M (fun fs' acc' =>
        Nat.rec (motive := fun _ => Bool)
          (pushStep obs (Nat.shiftRight tk 6) (Nat.sub k (Nat.mod (Nat.shiftRight tk 1) 32))
            q B M acc' dep ps fs' s (fun st' => ih (Nat.succ t) e st'))
          (fun _ _ => emitStep mul q acc' dep rp rv (ih (Nat.succ t) (Nat.succ e) s))
          (Nat.mod tk 2)) (Nat.mod (Nat.shiftRight tk 1) 32) fs acc) st

noncomputable def srun (fuel : Nat) : Nat → Nat → SStk → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → SStk → Bool) (fun _ e _ => Nat.ble nr e)
    (fun _ ih t e st =>
      (fun rc => sbody obs mul ih t e (Nat.mod (Nat.shiftRight T (Nat.mul 16 t)) 65536) (pth rc) (vl rc) st)
      (Nat.mod (Nat.shiftRight N (Nat.mul 168 e)) 0x1000000000000000000000000000000000000000000)) fuel

theorem srun_succ (fuel t e : Nat) (st : SStk) :
    srun obs mul T N nr (fuel+1) t e st =
      sbody obs mul (srun obs mul T N nr fuel) t e (Nat.mod (Nat.shiftRight T (Nat.mul 16 t)) 65536)
        (pth ((PT.leaf N).rd e)) (vl ((PT.leaf N).rd e)) st := rfl
end

/-! ### soundness -/

def cell (v B M t : Nat) : Nat :=
  Nat.div (Nat.mul (lane M t) (Nat.div (Nat.mul (lane M t) (lane v t)) (Nat.add (lane v t) (lane B t)))) (lane B t)

/-- eight neighbouring cells -/
def block (v k B M : Nat) : Nat :=
  cell v B M (8*k+7) + (cell v B M (8*k+6) + (cell v B M (8*k+5) + (cell v B M (8*k+4) +
  (cell v B M (8*k+3) + (cell v B M (8*k+2) + (cell v B M (8*k+1) + cell v B M (8*k)))))))

def BlocksOK (v : Nat) : Nat → List Blk → Prop
  | 0, fs => fs = []
  | _+1, [] => False
  | k+1, f::r => (∀ B M, f B M ≤ block v k B M) ∧ BlocksOK v k r

def WordsOK (P : Nat → Nat) (i : Nat) : Nat → List Nat → Prop
  | _, [] => True
  | dep, w::r => w = P (i-(dep+1)) ∧ WordsOK P i (dep+1) r

/-- the summand attached to a gap list -/
def fgs (g : Grid) (i : Nat) (gs : List Nat) (t : Nat) : Nat := term g i t (oldG g i t 1 gs)

structure SFr (g : Grid) (P : Nat → Nat) (i q B M acc k dep : Nat) (ps : List Nat) (fs : List Blk)
    (gs : List Nat) : Prop where
  len : gs.length = dep
  hdep : dep ≤ 16
  small : ∀ x ∈ gs, x < 255
  word : enc gs = q
  b : ∀ t, lane B t = (oldG g i t 1 gs).1 ∧ (oldG g i t 1 gs).1 ≤ dep * 2^56
  m : ∀ t, lane M t = (oldG g i t 1 gs).2 ∧ (oldG g i t 1 gs).2 ≤ dep * 2^64
  acc : acc + sumSeq (fgs g i gs) (8*k) ≤ sumSeq (fgs g i gs) 168
  hk : k ≤ 21
  ps : WordsOK P i dep ps
  fs : BlocksOK (P i) k fs

theorem sum_congr {f h : Nat → Nat} (m : Nat) : ∀ n, m ≤ n → (∀ t, m ≤ t → t < n → f t = h t) →
    sumSeq f n + sumSeq h m = sumSeq h n + sumSeq f m := by
  intro n
  induction n with
  | zero => intro hm _; have : m = 0 := by omega
            subst this; rfl
  | succ n ih =>
    intro hm e
    by_cases c : m = n+1
    · subst c; omega
    · have := ih (by omega) (fun t h1 h2 => e t h1 (by omega))
      rw [sumSeq, sumSeq, e n (by omega) (by omega)]
      omega

section
variable {g : Grid} {P : Nat → Nat} {i : Nat}

theorem cell_eq (hi : streamOK g P i = true)
    {B M t : Nat} {gs : List Nat} (h1 : lane B t = (oldG g i t 1 gs).1)
    (h2 : lane M t = (oldG g i t 1 gs).2) : cell (P i) B M t = fgs g i gs t := by
  have := (stream_spec g P i hi t).1
  unfold cell fgs term
  rw [this, h1, h2]
  rfl

theorem adv_sound (hi : streamOK g P i = true) {q B M dep : Nat} {ps : List Nat} {gs : List Nat}
    (K : List Blk → Nat → Bool) (Q : Prop) (n : Nat) : ∀ (k : Nat) (fs : List Blk) (acc : Nat),
    SFr g P i q B M acc k dep ps fs gs →
    (∀ fs' acc', SFr g P i q B M acc' (k-n) dep ps fs' gs → K fs' acc' = true → Q) →
    adv B M K n fs acc = true → Q := by
  induction n with
  | zero => intro k fs acc F hK h; exact hK fs acc F h
  | succ n ih =>
    intro k fs acc F hK h
    cases fs with
    | nil => cases h
    | cons f r =>
      cases k with
      | zero => exact absurd F.fs (by simp [BlocksOK])
      | succ k =>
        have c := F.fs
        refine ih k r (Nat.add (f B M) acc) ?_ ?_ h
        · refine { F with acc := ?_, hk := by have := F.hk; omega, fs := c.2 }
          have e := c.1 B M
          have s (t) := cell_eq hi (F.b t).1 (F.m t).1
          have a := F.acc
          generalize sumSeq (fgs g i gs) 168 = total at a ⊢
          rw [show 8*(k+1) = 8*k+7+1 by omega] at a
          simp only [sumSeq] at a
          change f B M + acc + _ ≤ _
          unfold block at e
          rw [s (8*k+7), s (8*k+6), s (8*k+5), s (8*k+4), s (8*k+3), s (8*k+2), s (8*k+1), s (8*k)] at e
          omega
        · intro fs' acc' F'
          exact hK fs' acc' (by rw [Nat.succ_sub_succ]; exact F')

theorem lane_bound (w t : Nat) : lane w t < W := Nat.mod_lt _ (by decide)

theorem push_frame (hP : ∀ j, j ≤ i → streamOK g P j = true) (hr : g.rad = 82)
    {q B M acc k dep w gap k' : Nat} {ps : List Nat} {fs : List Blk} {gs : List Nat}
    (F : SFr g P i q B M acc k dep (w::ps) fs gs) (hk : k = k')
    (h1 : 165 ≤ 8*k'+gap*g.obs) (h2 : dep < 16) (h3 : gap < 255) :
    SFr g P i (q+(gap+1)*256^dep) (w >>> (96*(gap*g.obs)) + B) (gap*(w >>> (96*(gap*g.obs)))+M)
      acc k' (dep+1) ps fs (gs++[gap]) := by
  subst hk
  have hw : w = P (i-(dep+1)) := F.ps.1
  have sp := stream_spec g P (i-(dep+1)) (hP _ (Nat.sub_le _ _))
  have hx (t) : lane (w >>> (96*(gap*g.obs))) t = mass g (i-(dep+1)) (t+gap*g.obs) := by
    have := lane_shift w (gap*g.obs) t
    rw [show w >>> (96*(gap*g.obs)) = shift w (gap*g.obs) from rfl, this, hw, (sp _).1, Nat.add_comm t]
  have e (t) := oldG_snoc g i t gap gs 1
  simp only [F.len, show 1+dep = dep+1 by omega] at e
  have mb (t) := (sp t).2
  have gb (t) : gap*mass g (i-(dep+1)) t ≤ 255*2^56 := Nat.mul_le_mul (by omega) (mb t)
  have Wv : W = 2^96 := rfl
  refine ⟨by simp [F.len], h2, ?_, ?_, ?_, ?_, ?_, F.hk, F.ps.2, F.fs⟩
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact F.small x h
    · simp at h; omega
  · rw [enc_snoc, F.word, F.len]
  · intro t
    have a := F.b t
    have c := lane_combine (w >>> (96*(gap*g.obs))) B 1 (fun t => by
      have a := F.b t; have := mb (t+gap*g.obs); rw [hx, Nat.one_mul, a.1]
      have : dep*2^56 ≤ 16*2^56 := Nat.mul_le_mul_right _ (by omega)
      omega) t
    rw [Nat.one_mul, Nat.one_mul, hx, a.1] at c
    rw [e]
    have := mb (t+gap*g.obs)
    exact ⟨by rw [c, Nat.add_comm], by simp only [Nat.add_mul]; omega⟩
  · intro t
    have a := F.m t
    have c := lane_combine (w >>> (96*(gap*g.obs))) M gap (fun t => by
      have a := F.m t; have := gb (t+gap*g.obs); rw [hx, a.1]
      have : dep*2^64 ≤ 16*2^64 := Nat.mul_le_mul_right _ (by omega)
      omega) t
    rw [hx, a.1] at c
    rw [e]
    have := gb (t+gap*g.obs)
    exact ⟨by rw [c, Nat.add_comm], by simp only [Nat.add_mul]; omega⟩
  · have := sum_congr (f := fgs g i (gs++[gap])) (h := fgs g i gs) (8*k) 168
      (by have := F.hk; omega) (fun t h _ => by
        have z : mass g (i-(dep+1)) (t+gap*g.obs) = 0 := by
          unfold mass; rw [ite_eq_right (by omega)]
        unfold fgs; rw [e, z]; rfl)
    have := F.acc
    omega

theorem sum_tail (f : Nat → Nat) (m : Nat) : ∀ n, m ≤ n → (∀ t, m ≤ t → f t = 0) →
    sumSeq f n = sumSeq f m := by
  intro n
  induction n with
  | zero => intro h _; have : m = 0 := by omega
            subst this; rfl
  | succ n ih =>
    intro h z
    by_cases c : m = n+1
    · subst c; rfl
    · rw [sumSeq, z n (by omega), ih (by omega) z, Nat.zero_add]

theorem sumSeq_ext {f h : Nat → Nat} (e : ∀ t, f t = h t) (n : Nat) : sumSeq f n = sumSeq h n := by
  rw [show f = h from funext e]

theorem gapsL_small (a : Nat) (hd : g.d ≤ 5) (ha : a < 43) (z : List Nat) : ∀ j, j+z.length ≤ 17 →
    ∀ x ∈ gapsL g.d a j z, x < 255 := by
  induction z with
  | nil => intro j _ x h; simp [gapsL] at h
  | cons y z ih =>
    intro j hj x h
    rw [List.length_cons] at hj
    rcases List.mem_cons.mp h with rfl | h
    · have := Nat.mul_le_mul hd (show j ≤ 17 by omega)
      omega
    · exact ih (j+1) (by omega) x h

theorem emit_sound (hs : g.star = 43) (hd : g.d ≤ 5) (hr : g.rad = 82) {mul : Nat}
    (hm : mul = 1000*g.mesh*g.mesh)
    {q B M acc k dep v : Nat} {ps : List Nat} {fs : List Blk} {gs : List Nat}
    (F : SFr g P i q B M acc k dep ps fs gs) (h1 : v*0x100000000000000 ≤ acc*mul) (h2 : 1 ≤ dep) :
    SOb g i q v := by
  intro a z ha hz e
  have ee : gapsL g.d a 1 z = gs :=
    enc_inj (gapsL_small a hd (by omega) z 1 (by omega)) F.small (e.trans F.word.symm)
  have hne : z ≠ [] := by
    intro h
    subst h
    have := F.len
    rw [← ee] at this
    simp [gapsL] at this
    omega
  have sm : sumSeq (sample g i a z) (2*g.rad+1) = sumSeq (fgs g i gs) 168 := by
    have h1 : sumSeq (sample g i a z) (2*g.rad+1) = sumSeq (fgs g i gs) (2*g.rad+1) :=
      sumSeq_ext (fun t => by simp only [sample, fgs, term, old_eq, ee]) _
    have h2 := sum_tail (fgs g i gs) (2*g.rad+1) 168 (by omega) (fun t h => by
      have z : mass g i t = 0 := by unfold mass; rw [ite_eq_right (by omega)]
      simp [fgs, term, z])
    exact h1.trans h2.symm
  have ac : acc ≤ sumSeq (fgs g i gs) 168 := Nat.le_trans (Nat.le_add_right _ _) F.acc
  generalize sumSeq (fgs g i gs) 168 = total at sm ac
  unfold scatter
  rw [ite_eq_right (by intro h; rcases h with h | h; omega; exact hne h), sm,
    Nat.le_div_iff_mul_le (by decide)]
  have := Nat.mul_le_mul_right mul ac
  rw [hm] at this
  simp only [← Nat.mul_assoc] at this
  rw [hm] at h1
  simp only [← Nat.mul_assoc] at h1
  exact Nat.le_trans h1 this

noncomputable def SS (g : Grid) (P : Nat → Nat) (i : Nat) (s : SStk) : Prop :=
  SStk.rec True (fun q B M acc k dep ps fs _ r => (∃ gs, SFr g P i q B M acc k dep ps fs gs) ∧ r) s

theorem SS.push {q B M acc k dep : Nat} {ps : List Nat} {fs : List Blk} {s : SStk} {gs : List Nat}
    (h : SFr g P i q B M acc k dep ps fs gs) (h' : SS g P i s) :
    SS g P i (.push q B M acc k dep ps fs s) := And.intro ⟨gs,h⟩ h'

theorem srun_sound (hP : ∀ j, j ≤ i → streamOK g P j = true) (hs : g.star = 43) (hd : g.d ≤ 5)
    (hr : g.rad = 82) {obs mul T N nr : Nat} (ho : obs = g.obs) (hm : mul = 1000*g.mesh*g.mesh)
    (fuel : Nat) : ∀ t e st, SS g P i st → srun obs mul T N nr fuel t e st = true →
      ∀ k, e ≤ k → k < nr → SOb g i (pth ((PT.leaf N).rd k)) (vl ((PT.leaf N).rd k)) := by
  subst ho
  induction fuel with
  | zero =>
    intro t e st _ h k h1 h2
    have : nr ≤ e := Nat.le_of_ble_eq_true h
    omega
  | succ fuel ih =>
    intro t e st hst h
    rw [srun_succ] at h
    generalize Nat.mod (Nat.shiftRight T (Nat.mul 16 t)) 65536 = tk at h
    generalize hrp : pth ((PT.leaf N).rd e) = rp at h
    generalize hrv : vl ((PT.leaf N).rd e) = rv at h
    unfold sbody at h
    generalize Nat.mod (Nat.shiftRight tk 1) 32 = n at h
    generalize Nat.shiftRight tk 6 = gap at h
    cases st with
    | nil => cases h
    | push q B M acc k dep ps fs s =>
      obtain ⟨⟨gs,F⟩,hs'⟩ := hst
      refine adv_sound (hP i (Nat.le_refl _)) _ _ n k fs acc F ?_ h
      intro fs' acc' F' h
      rcases Nat.mod_two_eq_zero_or_one tk with f | f
      · change Nat.rec (motive := fun _ => Bool) _ _ (tk % 2) = true at h
        rw [f] at h
        obtain ⟨c1,h⟩ := andB_iff.mp h
        obtain ⟨c2,h⟩ := andB_iff.mp h
        obtain ⟨c3,h⟩ := andB_iff.mp h
        cases ps with
        | nil => cases h
        | cons w r =>
          exact ih _ _ _ (SS.push (push_frame hP hr F' rfl (Nat.le_of_ble_eq_true c1)
            (le_of_blt c2) (le_of_blt c3)) (SS.push F' hs')) h
      · change Nat.rec (motive := fun _ => Bool) _ _ (tk % 2) = true at h
        rw [f] at h
        obtain ⟨c1,h⟩ := andB_iff.mp h
        obtain ⟨c2,h⟩ := andB_iff.mp h
        obtain ⟨c3,h⟩ := andB_iff.mp h
        have c1 : rp = q := Nat.eq_of_beq_eq_true c1
        intro j j1 j2
        by_cases je : j = e
        · subst je
          rw [hrp, hrv, c1]
          exact emit_sound hs hd hr hm F' (Nat.le_of_ble_eq_true c2) (Nat.le_of_ble_eq_true c3)
        · exact ih _ _ _ hs' h j (by omega) j2

noncomputable def spageOK (obs mul T N nr fuel : Nat) (ps : List Nat) (fs : List Blk) : Bool :=
  andB (Nat.blt N (Nat.pow 2 (Nat.mul 168 nr)))
    (srun obs mul T N nr fuel 0 0 (.push 0 0 0 0 21 0 ps fs .nil))

theorem spage_sound (hP : ∀ j, j ≤ i → streamOK g P j = true) (hs : g.star = 43) (hd : g.d ≤ 5)
    (hr : g.rad = 82) {obs mul T N nr fuel : Nat} {ps : List Nat} {fs : List Blk}
    (ho : obs = g.obs) (hm : mul = 1000*g.mesh*g.mesh)
    (hps : WordsOK P i 0 ps) (hfs : BlocksOK (P i) 21 fs)
    (ok : spageOK obs mul T N nr fuel ps fs = true) : AllR (SOb g i) (.leaf N) := by
  obtain ⟨h1,ok⟩ := andB_iff.mp ok
  refine AllR.leaf N nr (SOb.zero g i 0) h1 (fun k hk => ?_)
  refine srun_sound hP hs hd hr ho hm fuel 0 0 _ (SS.push (gs := []) (s := .nil) ?_ True.intro) ok k (Nat.zero_le _) hk
  have z (t) : lane 0 t = 0 := by simp [lane]
  refine ⟨rfl, by omega, by simp, rfl, ?_, ?_, ?_, Nat.le_refl _, hps, hfs⟩
  · intro t; exact ⟨z t, Nat.zero_le _⟩
  · intro t; exact ⟨z t, Nat.zero_le _⟩
  · exact Nat.le_of_eq (Nat.zero_add _)
end

end ContactsV3.Row.Compact5
