/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.DB

@[expose] public section

/-! Lane D, part C: the twenty moments. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
namespace PanD
open Polynomial Finset
open Pan (Pol pkz RC red N0 ep dg fc fc_eq T20 M20 B20 Y1)

/-- `U` holds `f` up to `r` -/
def Near (U : ℕ) (f : ℝ → ℝ) (r : ℝ) : Prop := PN U ∧ ∀ v : ℝ, |v| ≤ 1 → |val U v-f v| ≤ r
def desc (a n : ℕ) (f : ℕ → ℕ) : List ℕ := ((List.range' a n).map f).reverse
def asc (a n : ℕ) (f : ℕ → ℕ) : List ℕ := (List.range' a n).map f
theorem desc_succ (a n : ℕ) (f : ℕ → ℕ) : desc a (n+1) f = f (a+n)::desc a n f := by
  unfold desc
  rw [List.range'_concat,List.map_append,List.reverse_append,one_mul]; rfl
theorem asc_succ (a n : ℕ) (f : ℕ → ℕ) : asc a (n+1) f = f a::asc (a+1) n f := by
  unfold asc; rw [List.range'_succ]; rfl
theorem desc_low (a n : ℕ) (f : ℕ → ℕ) : desc a (n+1) f = desc (a+1) n f++[f a] := by
  unfold desc; rw [List.range'_succ,List.map_cons,List.reverse_cons]
theorem desc_congr {a n : ℕ} {f g : ℕ → ℕ} (h : ∀ i, a ≤ i → i < a+n → f i = g i) : desc a n f = desc a n g := by
  unfold desc
  exact congrArg List.reverse (List.map_congr_left fun i hi => by rw [List.mem_range'_1] at hi; exact h i hi.1 hi.2)
theorem asc_congr {a n : ℕ} {f g : ℕ → ℕ} (h : ∀ i, a ≤ i → i < a+n → f i = g i) : asc a n f = asc a n g := by
  unfold asc
  exact List.map_congr_left fun i hi => by rw [List.mem_range'_1] at hi; exact h i hi.1 hi.2
theorem desc_rev (a n : ℕ) (f : ℕ → ℕ) : (desc a n f).reverse = asc a n f := List.reverse_reverse _

/-! ### The recursion of `momsD` -/
def StepL (E : ℕ) (Q : ℕ → Prop) : Prop := ∀ k : ℕ → List ℕ, red T20 M20 120 [] E k = [] ∨ ∃ U, red T20 M20 120 [] E k = k U ∧ Q U
noncomputable def mrec (R L : List ℕ) (N : ℕ) : ℕ → ℕ → ℕ → List ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List ℕ → List ℕ) (fun _ _ _ acc => acc) (fun _ ih s e ke acc =>
    red T20 M20 120 [] (Nat.sub (Nat.add (Nat.add (Nat.add (Pan.colF s R) (Pan.colF s L)) e) B20) (Nat.land ke Y1)) fun x =>
    red T20 M20 120 [] (Nat.sub (Nat.add (Pan.colF (Nat.add s 256) R) B20) (Pan.colF (Nat.add s 256) L)) fun y =>
      ih (Nat.add s 512) 0 (Nat.shiftRight ke 6144) (y::x::acc)) N
theorem mrec_ok {R L : List ℕ} {e ke : ℕ} {Q : ℕ → ℕ → Prop} {M : ℕ}
    (hE : ∀ i < M, StepL (Nat.sub (Nat.add (Nat.add (Nat.add (Pan.colF (512*i) R) (Pan.colF (512*i) L)) (if i = 0 then e else 0)) B20)
      (Nat.land (ke >>> (6144*i)) Y1)) (Q (2*i)))
    (hO : ∀ i < M, StepL (Nat.sub (Nat.add (Pan.colF (512*i+256) R) B20) (Pan.colF (512*i+256) L)) (Q (2*i+1))) :
    ∀ (N i : ℕ) (acc : List ℕ), i+N = M → mrec R L N (512*i) (if i = 0 then e else 0) (ke >>> (6144*i)) acc = [] ∨
      ∃ m, mrec R L N (512*i) (if i = 0 then e else 0) (ke >>> (6144*i)) acc = desc (2*i) (2*N) m++acc ∧ ∀ n, 2*i ≤ n → n < 2*i+2*N → Q n (m n)
  | 0, i, acc, _ => Or.inr ⟨fun _ => 0,rfl,fun n h h' => by omega⟩
  | N+1, i, acc, h => by
    rcases hE i (by omega) (fun x =>
      red T20 M20 120 [] (Nat.sub (Nat.add (Pan.colF (Nat.add (512*i) 256) R) B20) (Pan.colF (Nat.add (512*i) 256) L)) fun y =>
      mrec R L N (Nat.add (512*i) 512) 0 (Nat.shiftRight (ke >>> (6144*i)) 6144) (y::x::acc)) with h₁ | ⟨x,h₁,hx⟩
    · exact Or.inl h₁
    rcases hO i (by omega) (fun y => mrec R L N (Nat.add (512*i) 512) 0 (Nat.shiftRight (ke >>> (6144*i)) 6144) (y::x::acc)) with h₂ | ⟨y,h₂,hy⟩
    · exact Or.inl (h₁.trans h₂)
    have e₁ : Nat.add (512*i) 512 = 512*(i+1) := rfl
    have e₂ : Nat.shiftRight (ke >>> (6144*i)) 6144 = ke >>> (6144*(i+1)) := by
      show (ke >>> (6144*i)) >>> 6144 = _
      rw [←Nat.shiftRight_add,mul_add,mul_one]
    have e₃ : (0:ℕ) = if i+1 = 0 then e else 0 := by rw [if_neg (Nat.succ_ne_zero i)]
    have h₃ := h₁.trans h₂
    rw [e₁,e₂] at h₃
    have h₄ := mrec_ok hE hO N (i+1) (y::x::acc) (by omega)
    rw [←e₃] at h₄
    rcases h₄ with h₄ | ⟨m,h₄,hm⟩
    · exact Or.inl (h₃.trans h₄)
    refine Or.inr ⟨fun n => if n = 2*i then x else if n = 2*i+1 then y else m n,h₃.trans (h₄.trans ?_),fun n a b => ?_⟩
    · rw [show 2*(N+1) = 2*N+1+1 by ring,desc_low,desc_low,List.append_assoc,List.append_assoc,show 2*i+1+1 = 2*(i+1) by ring]
      have e₄ : desc (2*(i+1)) (2*N) (fun n => if n = 2*i then x else if n = 2*i+1 then y else m n) = desc (2*(i+1)) (2*N) m :=
        desc_congr fun n a b => by rw [if_neg (by omega),if_neg (by omega)]
      rw [e₄]; simp
    · (try dsimp only)
      split_ifs with c d
      · rw [c]; exact hx
      · rw [d]; exact hy
      · exact hm n (by omega) (by omega)

variable {f : ℕ × ℕ → ℕ} {R L : Prs}
theorem mom_even (hR : PrsOk f R) (hL : PrsOk f L) {i U₀ z : ℕ} (hi : i < 10) (h₀ : PN U₀)
    (hz : z = N0*((if i = 0 then 2^104 else 0)+wt R (2*i)+wt L (2*i))) :
    StepL (Nat.sub (Nat.add (Nat.add (Nat.add (Pan.colF (512*i) (DL f R)) (Pan.colF (512*i) (DL f L))) (if i = 0 then 2^104*U₀ else 0)) B20) z)
      fun U => Near U (fun v => ((if i = 0 then val U₀ v else 0)+(mo f R (2*i) v+(-1)^(2*i)*mo f L (2*i) v))/2^16) (24/2^104) := by
  intro k
  have e : 512*i = 256*(2*i) := by ring
  have hn : 2*i < 20 := by omega
  rw [e,colF_DL hR hn,colF_DL hL hn]
  have l₀ : Lin 24 ((if i = 0 then 2^104*U₀ else 0:ℕ)-N0*(if i = 0 then 2^104 else 0:ℕ)) (2^104*2^124) (fun v => 2^208*(if i = 0 then val U₀ v else 0)) := by
    split_ifs with c
    · exact (((Lin.of h₀).smul (2^104)).mono (by norm_num)).cast (by push_cast; ring) |>.of_eq fun v => by push_cast; ring
    · exact ((Lin.zero.mono (by norm_num)).cast (by simp)).of_eq fun v => by simp
  have l := (l₀.add ((lin_sum hn hR.row hR.val).add (lin_sum hn hL.row hL.val)))
  have hl₁ : (R.length:ℤ) ≤ 3000 := by exact_mod_cast hR.len
  have hl₂ : (L.length:ℤ) ≤ 3000 := by exact_mod_cast hL.len
  rcases red_lin Pan.rc20 ([]:List ℕ) k (l.mono (by nlinarith)) (b:=z)
      (a:=(R.map fun x => dg x.1 (256*(2*i))*f x.2).sum+(L.map fun x => dg x.1 (256*(2*i))*f x.2).sum+(if i = 0 then 2^104*U₀ else 0)+B20) (by
    rw [hz]
    push_cast; ring) with h | ⟨U,h₁,h₂,h₃⟩
  · exact Or.inl h
  refine Or.inr ⟨U,h₁,h₂,fun v hv => ?_⟩
  have := h₃ v hv
  convert this using 3
  rw [pow_mul,neg_one_sq,one_pow]; ring
theorem mom_odd (hR : PrsOk f R) (hL : PrsOk f L) {i : ℕ} (hi : i < 10) (hz : wt R (2*i+1) = wt L (2*i+1)) :
    StepL (Nat.sub (Nat.add (Pan.colF (512*i+256) (DL f R)) B20) (Pan.colF (512*i+256) (DL f L)))
      fun U => Near U (fun v => (mo f R (2*i+1) v+(-1)^(2*i+1)*mo f L (2*i+1) v)/2^16) (24/2^104) := by
  intro k
  have e : 512*i+256 = 256*(2*i+1) := by ring
  have hn : 2*i+1 < 20 := by omega
  rw [e,colF_DL hR hn,colF_DL hL hn]
  have l := (lin_sum hn hR.row hR.val).add ((lin_sum hn hL.row hL.val).smul (-1))
  have hl₁ : (R.length:ℤ) ≤ 3000 := by exact_mod_cast hR.len
  have hl₂ : (L.length:ℤ) ≤ 3000 := by exact_mod_cast hL.len
  rcases red_lin Pan.rc20 ([]:List ℕ) k (l.mono (by rw [abs_neg,abs_one]; nlinarith)) (b:=(L.map fun x => dg x.1 (256*(2*i+1))*f x.2).sum)
      (a:=(R.map fun x => dg x.1 (256*(2*i+1))*f x.2).sum+B20) (by
    have hz' : (wt R (2*i+1):ℤ) = wt L (2*i+1) := by exact_mod_cast hz
    push_cast; rw [hz']; ring) with h | ⟨U,h₁,h₂,h₃⟩
  · exact Or.inl h
  refine Or.inr ⟨U,h₁,h₂,fun v hv => ?_⟩
  have := h₃ v hv
  convert this using 3
  rw [pow_succ,pow_mul,neg_one_sq,one_pow]; push_cast; ring

/-- the exact combination that the moment `n` holds -/
noncomputable def tot (f : ℕ × ℕ → ℕ) (U₀ : ℕ) (R L : Prs) (n : ℕ) (v : ℝ) : ℝ :=
  (if n = 0 then val U₀ v else 0)+(mo f R n v+(-1)^n*mo f L n v)
/-- **the twenty moments** -/
theorem momsD_ok (hR : PrsOk f R) (hL : PrsOk f L) {U₀ ke : ℕ} (h₀ : PN U₀)
    (hk : ∀ i < 10, Nat.land (ke >>> (6144*i)) Y1 = N0*((if i = 0 then 2^104 else 0)+wt R (2*i)+wt L (2*i)))
    (hw : ∀ i < 10, wt R (2*i+1) = wt L (2*i+1)) :
    Pan.momsD (2^104*U₀) ke (DL f R) (DL f L) = [] ∨ ∃ m, Pan.momsD (2^104*U₀) ke (DL f R) (DL f L) = desc 0 20 m ∧
      ∀ n < 20, Near (m n) (fun v => tot f U₀ R L n v/2^16) (24/2^104) := by
  have h := mrec_ok (R:=DL f R) (L:=DL f L) (e:=2^104*U₀) (ke:=ke) (M:=10) (Q:=fun n U => Near U (fun v => tot f U₀ R L n v/2^16) (24/2^104))
    (fun i hi k => ?_) (fun i hi k => ?_) 10 0 [] rfl
  · rw [mul_zero,mul_zero,if_pos rfl,Nat.shiftRight_zero,mul_zero] at h
    simp only [List.append_nil] at h
    rcases h with h | ⟨m,h₁,h₂⟩
    · exact Or.inl h
    · exact Or.inr ⟨m,h₁,fun n hn => h₂ n (Nat.zero_le _) (by omega)⟩
  · have := mom_even hR hL hi h₀ (hk i hi) k
    simpa only [tot,show (2*i = 0) = (i = 0) by simp] using this
  · have := mom_odd hR hL hi (hw i hi) k
    simpa only [tot,if_neg (Nat.succ_ne_zero (2*i)),zero_add] using this
end PanD
