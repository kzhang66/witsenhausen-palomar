/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.DD

@[expose] public section

/-! Lane D, part E: the coefficients of the force and price polynomials. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
namespace PanD
open Polynomial Finset
open Pan (Pol pkz RC red N0 ep dg fc fc_eq T4 M4 B4 Pc Kc)

/-- shifted sequences -/
def shN (z : ℕ) (f : ℕ → ℕ) (n k : ℕ) : ℕ := if n < k then z else f (n-k)
noncomputable def shR (f : ℕ → ℝ) (n k : ℕ) : ℝ := if n < k then 0 else f (n-k)
theorem shN_succ (z : ℕ) (f : ℕ → ℕ) (n k : ℕ) : shN z f (n+1) (k+1) = shN z f n k := by
  unfold shN; rw [Nat.add_sub_add_right]; simp only [Nat.add_lt_add_iff_right]
theorem shN_one (z : ℕ) (f : ℕ → ℕ) (n : ℕ) : shN z f (n+1) 1 = f n := by unfold shN; rw [if_neg (by omega),Nat.add_sub_cancel]
noncomputable def FC (B D Z : ℕ → ℝ) (n : ℕ) : ℝ :=
  8*shR B n 2+256*(n+1)*D (n+1)+16*(n+1)*shR Z n 1-128*(n+1)*B n-16*shR D n 1-shR Z n 3
noncomputable def PC (B D Z : ℕ → ℝ) (n : ℕ) : ℝ := 16*D n+shR Z n 2-8*shR B n 1

def pcL (z : ℕ → ℕ) (n : ℕ) : Pc := ⟨shN 0 z n 1*((n+1)*2^4),shN 0 z n 3,shN 0 z n 2,n+1⟩
theorem pcs_eq (z : ℕ → ℕ) : ∀ (N n : ℕ), Pan.pcs (asc n N z) n (shN 0 z n 1) (shN 0 z n 2) (shN 0 z n 3) = (List.range' n N).map (pcL z)
  | 0, _ => rfl
  | N+1, n => by
    have e : ∀ (a b c x : ℕ) (l : List ℕ), Pan.pcs (x::l) n a b c = fc (Nat.mul a (Nat.shiftLeft (Nat.succ n) 4)) fun p => fc (Nat.succ n) fun n =>
      Pc.mk p c b n::Pan.pcs l n x a b := fun _ _ _ _ _ => rfl
    rw [asc_succ,e,fc_eq,fc_eq,List.range'_succ,List.map_cons]
    have h := pcs_eq z N (n+1)
    rw [shN_one,shN_succ,shN_succ] at h
    rw [show Nat.succ n = n+1 from rfl,h]
    refine congrArg (·::_) ?_
    unfold pcL
    rw [show Nat.shiftLeft (n+1) 4 = (n+1)*2^4 from Nat.shiftLeft_eq _ _]; rfl
theorem pcs_ok (z : ℕ → ℕ) (N : ℕ) : Pan.pcs (asc 0 N z) 0 0 0 0 = (List.range' 0 N).map (pcL z) := pcs_eq z N 0

theorem shN_val (f : ℕ → ℕ) (n k : ℕ) (v : ℝ) : val (shN N0 f n k) v = shR (fun i => val (f i) v) n k := by
  unfold shN shR; split_ifs
  · exact val_N0 v
  · rfl
theorem shN_cast (f : ℕ → ℕ) (n k : ℕ) : (shN 0 f n k:ℝ)/2^104 = shR (fun i => (f i:ℝ)/2^104) n k := by
  unfold shN shR; split_ifs <;> simp
theorem shN_pn {f : ℕ → ℕ} {N : ℕ} (h : ∀ n < N, PN (f n)) {n : ℕ} (hn : n < N) (k : ℕ) : PN (shN N0 f n k) := by
  unfold shN; split_ifs
  · exact pn_N0
  · exact h _ (by omega)
theorem shN_le {f : ℕ → ℕ} {N B : ℕ} (h : ∀ n < N, f n ≤ B) {n : ℕ} (hn : n < N) (k : ℕ) : shN 0 f n k ≤ B := by
  unfold shN; split_ifs
  · exact Nat.zero_le _
  · exact h _ (by omega)

/-- result `U` against a value -/
def At (U : ℕ) (f : ℝ → ℝ) (r : ℝ) : Prop := PN U ∧ ∀ v : ℝ, |v| ≤ 1 → |val U v-f v| ≤ r

variable {f c : ℕ} {f₀ c₀ : ℝ}
theorem poly_f (hf : |(f:ℝ)/2^104-f₀| ≤ 1/2^104) (hf' : f ≤ 2^90) {b b2 d d1 zp zm n : ℕ} (hn : n < 20)
    (h₁ : PN b) (h₂ : PN b2) (h₃ : PN d) (h₄ : PN d1) (h₅ : zp ≤ 2^126) (h₆ : zm ≤ 2^117) (k : ℕ → Bool) :
    red T4 M4 104 false (Nat.sub (Nat.add (Nat.mul (Nat.add (Nat.add (Nat.add (Nat.mul 8 b2) (Nat.mul d (Nat.shiftLeft (Nat.mul 128 (n+1)) 1))) (Nat.mul N0 (Nat.add (Nat.mul 128 (n+1)) 16))) zp) f) B4)
          (Nat.mul (Nat.add (Nat.add (Nat.add (Nat.mul b (Nat.mul 128 (n+1))) (Nat.mul 16 d1)) (Nat.mul N0 (Nat.add (Nat.shiftLeft (Nat.mul 128 (n+1)) 1) 8))) zm) f)) k = false ∨
    ∃ U, red T4 M4 104 false (Nat.sub (Nat.add (Nat.mul (Nat.add (Nat.add (Nat.add (Nat.mul 8 b2) (Nat.mul d (Nat.shiftLeft (Nat.mul 128 (n+1)) 1))) (Nat.mul N0 (Nat.add (Nat.mul 128 (n+1)) 16))) zp) f) B4)
          (Nat.mul (Nat.add (Nat.add (Nat.add (Nat.mul b (Nat.mul 128 (n+1))) (Nat.mul 16 d1)) (Nat.mul N0 (Nat.add (Nat.shiftLeft (Nat.mul 128 (n+1)) 1) 8))) zm) f)) k = k U ∧
      At U (fun v => (8*val b2 v+256*(n+1)*val d v+zp/2^104-128*(n+1)*val b v-16*val d1 v-zm/2^104)*f₀) (1/2^64) := by
  have e₂ : Nat.shiftLeft (Nat.mul 128 (n+1)) 1 = 128*(n+1)*2 := Nat.shiftLeft_eq _ _
  rw [e₂]
  have hn' : ((n:ℤ)+1) ≤ 20 := by exact_mod_cast hn
  have hn0 : (0:ℤ) ≤ (n:ℤ)+1 := by positivity
  have l := (((((Lin.of h₂).smul 8).add ((Lin.of h₃).smul (256*((n:ℤ)+1)))).add (((Lin.of h₁).smul (-(128*((n:ℤ)+1)))).add ((Lin.of h₄).smul (-16)))).add
    (Lin.const ((zp:ℤ)-zm) (D:=24) (by norm_num))).smul f
  have hz : |(zp:ℤ)-zm| ≤ 2^126 := by
    have a : (zp:ℤ) ≤ 2^126 := by exact_mod_cast h₅
    have b : (zm:ℤ) ≤ 2^126 := by exact_mod_cast h₆.trans (by norm_num)
    rw [abs_le]; constructor <;> linarith [Int.natCast_nonneg zp,Int.natCast_nonneg zm]
  have hfz : (f:ℤ) ≤ 2^90 := by exact_mod_cast hf'
  rcases red_lin Pan.rc4 false k (l.mono (by
      rw [abs_of_nonneg (Int.natCast_nonneg f),abs_neg,abs_of_nonneg (mul_nonneg (by norm_num) hn0),abs_of_nonneg (mul_nonneg (by norm_num) hn0)]
      have : |(8:ℤ)| * 2^124+256*((n:ℤ)+1)*2^124+(128*((n:ℤ)+1)*2^124+|(-16:ℤ)| * 2^124)+|(zp:ℤ)-zm| ≤ 2^140 := by
        rw [abs_of_pos (by norm_num : (0:ℤ) < 8),show |(-16:ℤ)| = 16 by norm_num]
        nlinarith
      refine (mul_le_mul hfz this (by positivity) (by positivity)).trans (by norm_num)))
    (a:=(8*b2+d*(128*(n+1)*2)+N0*(128*(n+1)+16)+zp)*f+B4) (b:=(b*(128*(n+1))+16*d1+N0*(128*(n+1)*2+8)+zm)*f) (by push_cast; ring) with h | ⟨U,h,h',h₀⟩
  · exact Or.inl h
  refine Or.inr ⟨U,h,h',fun v hv => ?_⟩
  have g := h₀ v hv
  have c₁ := val_cap h₁ hv
  have c₂ := val_cap h₂ hv
  have c₃ := val_cap h₃ hv
  have c₄ := val_cap h₄ hv
  have nr : ((n:ℝ)+1) ≤ 20 := by exact_mod_cast hn
  have nr0 : (0:ℝ) ≤ (n:ℝ)+1 := by positivity
  have z₁ : |(zp:ℝ)-zm| ≤ 2^126 := by exact_mod_cast hz
  push_cast at g
  set S : ℝ := 8*val b2 v+256*(n+1)*val d v+zp/2^104-128*(n+1)*val b v-16*val d1 v-zm/2^104 with hS
  have hS' : |S| ≤ 2^39 := by
    have e : S = 8*val b2 v+256*(((n:ℝ)+1)*val d v)-128*(((n:ℝ)+1)*val b v)-16*val d1 v+((zp:ℝ)-zm)/2^104 := by rw [hS]; ring
    have q₁ : |((n:ℝ)+1)*val d v| ≤ 20*2^25 := by rw [abs_mul,abs_of_nonneg nr0]; exact mul_le_mul nr c₃ (abs_nonneg _) (by norm_num)
    have q₂ : |((n:ℝ)+1)*val b v| ≤ 20*2^25 := by rw [abs_mul,abs_of_nonneg nr0]; exact mul_le_mul nr c₁ (abs_nonneg _) (by norm_num)
    have q₃ : |((zp:ℝ)-zm)/2^104| ≤ 2^22 := by
      rw [abs_div,abs_of_pos (show (0:ℝ) < 2^104 by positivity),div_le_iff₀ (by positivity)]
      exact z₁.trans_eq (by norm_num)
    rw [e]
    rw [abs_le] at c₂ c₄ q₁ q₂ q₃ ⊢
    norm_num at c₂ c₄ q₁ q₂ q₃ ⊢
    constructor <;> linarith [c₂.1,c₂.2,c₄.1,c₄.2,q₁.1,q₁.2,q₂.1,q₂.2,q₃.1,q₃.2]
  have e : val U v-S*f₀ = (val U v-(f:ℝ)*S/2^104)+S*(f/2^104-f₀) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add (b:=24/2^104) (d:=2^39*(1/2^104)) ?_ ?_).trans (by norm_num))
  · refine le_of_eq_of_le (congrArg abs ?_) g
    rw [hS]; field_simp; ring
  · rw [abs_mul]; exact mul_le_mul hS' hf (abs_nonneg _) (by positivity)
theorem poly_c (hf : |(c:ℝ)/2^104-c₀| ≤ 1/2^104) (hf' : c ≤ 2^93) {d0 b1 zq : ℕ}
    (h₁ : PN d0) (h₂ : PN b1) (h₅ : zq ≤ 2^117) (k : ℕ → Bool) :
    red T4 M4 104 false (Nat.sub (Nat.add (Nat.mul (Nat.add (Nat.add (Nat.mul 16 d0) (Nat.shiftLeft N0 3)) zq) c) B4)
          (Nat.mul (Nat.add (Nat.mul 8 b1) (Nat.shiftLeft N0 4)) c)) k = false ∨
    ∃ U, red T4 M4 104 false (Nat.sub (Nat.add (Nat.mul (Nat.add (Nat.add (Nat.mul 16 d0) (Nat.shiftLeft N0 3)) zq) c) B4)
          (Nat.mul (Nat.add (Nat.mul 8 b1) (Nat.shiftLeft N0 4)) c)) k = k U ∧
      At U (fun v => (16*val d0 v+zq/2^104-8*val b1 v)*c₀) (1/2^64) := by
  rw [show Nat.shiftLeft N0 3 = N0*2^3 from Nat.shiftLeft_eq _ _,show Nat.shiftLeft N0 4 = N0*2^4 from Nat.shiftLeft_eq _ _]
  have l := ((((Lin.of h₁).smul 16).add ((Lin.of h₂).smul (-8))).add (Lin.const (zq:ℤ) (D:=24) (by norm_num))).smul c
  have hz : |(zq:ℤ)| ≤ 2^117 := by rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact_mod_cast h₅
  have hfz : (c:ℤ) ≤ 2^93 := by exact_mod_cast hf'
  rcases red_lin Pan.rc4 false k (l.mono (by
      rw [abs_of_nonneg (Int.natCast_nonneg c)]
      have : |(16:ℤ)| * 2^124+|(-8:ℤ)| * 2^124+|(zq:ℤ)| ≤ 2^140 := by
        rw [abs_of_pos (by norm_num : (0:ℤ) < 16),show |(-8:ℤ)| = 8 by norm_num]; linarith [show (16:ℤ)*2^124+8*2^124+2^117 ≤ 2^140 by norm_num]
      refine (mul_le_mul hfz this (by positivity) (by positivity)).trans (by norm_num)))
    (a:=(16*d0+N0*2^3+zq)*c+B4) (b:=(8*b1+N0*2^4)*c) (by push_cast; ring) with h | ⟨U,h,h',h₀⟩
  · exact Or.inl h
  refine Or.inr ⟨U,h,h',fun v hv => ?_⟩
  have g := h₀ v hv
  have c₁ := val_cap h₁ hv
  have c₂ := val_cap h₂ hv
  have z₁ : |(zq:ℝ)| ≤ 2^117 := by exact_mod_cast hz
  push_cast at g
  set S : ℝ := 16*val d0 v+zq/2^104-8*val b1 v with hS
  have hS' : |S| ≤ 2^39 := by
    have q₃ : |(zq:ℝ)/2^104| ≤ 2^13 := by
      rw [abs_div,abs_of_pos (show (0:ℝ) < 2^104 by positivity),div_le_iff₀ (by positivity)]
      exact z₁.trans_eq (by norm_num)
    rw [hS]
    rw [abs_le] at c₂ c₁ q₃ ⊢
    norm_num at c₂ c₁ q₃ ⊢
    constructor <;> linarith [c₂.1,c₂.2,c₁.1,c₁.2,q₃.1,q₃.2]
  have e : val U v-S*c₀ = (val U v-(c:ℝ)*S/2^104)+S*(c/2^104-c₀) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add (b:=24/2^104) (d:=2^39*(1/2^104)) ?_ ?_).trans (by norm_num))
  · refine le_of_eq_of_le (congrArg abs ?_) g
    rw [hS]; field_simp; ring
  · rw [abs_mul]; exact mul_le_mul hS' hf (abs_nonneg _) (by positivity)

variable (hf : |(f:ℝ)/2^104-f₀| ≤ 1/2^104) (hf' : f ≤ 2^90) (hc : |(c:ℝ)/2^104-c₀| ≤ 1/2^104) (hc' : c ≤ 2^93)
include hf hf' hc hc' in
theorem polys_ok {b e z : ℕ → ℕ} (hb : ∀ n < 20, PN (b n)) (he : ∀ n < 21, PN (e n)) (hz : ∀ n < 20, z n ≤ 2^117) :
    ∀ (N n : ℕ) (F C : List ℕ) (k : List ℕ → List ℕ → Bool), n+N = 20 →
    Pan.polys ⟨f,c⟩ ((List.range' n N).map (pcL z)) (asc n N b) (shN N0 b n 1) (shN N0 b n 2) (asc (n+1) N e) (e n) (shN N0 e n 1) F C k = false ∨
    ∃ p q : ℕ → ℕ, Pan.polys ⟨f,c⟩ ((List.range' n N).map (pcL z)) (asc n N b) (shN N0 b n 1) (shN N0 b n 2) (asc (n+1) N e) (e n) (shN N0 e n 1) F C k =
        k (desc n N p++F) (desc n N q++C) ∧
      ∀ i, n ≤ i → i < 20 → At (p i) (fun v => FC (fun i => val (b i) v) (fun i => val (e i) v) (fun i => (z i:ℝ)/2^104) i*f₀) (1/2^64) ∧
        At (q i) (fun v => PC (fun i => val (b i) v) (fun i => val (e i) v) (fun i => (z i:ℝ)/2^104) i*c₀) (1/2^64)
  | 0, n, F, C, k, h => Or.inr ⟨fun _ => 0,fun _ => 0,rfl,fun i h₁ h₂ => by omega⟩
  | N+1, n, F, C, k, h => by
    have hn : n < 20 := by omega
    have E : ∀ (P : Pc) (l : List Pc) (b' : ℕ) (bs : List ℕ) (b1 b2 d : ℕ) (ds : List ℕ) (d0 d1 : ℕ), Pan.polys ⟨f,c⟩ (P::l) (b'::bs) b1 b2 (d::ds) d0 d1 F C k =
      Pc.rec (motive := fun _ => Bool) (fun zp zm zq n => fc (Nat.mul 128 n) fun n1 => 
        red T4 M4 104 false (Nat.sub (Nat.add (Nat.mul (Nat.add (Nat.add (Nat.add (Nat.mul 8 b2) (Nat.mul d (Nat.shiftLeft n1 1))) (Nat.mul N0 (Nat.add n1 16))) zp) f) B4)
          (Nat.mul (Nat.add (Nat.add (Nat.add (Nat.mul b' n1) (Nat.mul 16 d1)) (Nat.mul N0 (Nat.add (Nat.shiftLeft n1 1) 8))) zm) f)) fun x =>
        red T4 M4 104 false (Nat.sub (Nat.add (Nat.mul (Nat.add (Nat.add (Nat.mul 16 d0) (Nat.shiftLeft N0 3)) zq) c) B4)
          (Nat.mul (Nat.add (Nat.mul 8 b1) (Nat.shiftLeft N0 4)) c)) fun y => Pan.polys ⟨f,c⟩ l bs b' b1 ds d d0 (x::F) (y::C) k) P := fun _ _ _ _ _ _ _ _ _ _ => rfl
    rw [List.range'_succ,List.map_cons,asc_succ,asc_succ,E]
    unfold pcL
    dsimp only
    rw [fc_eq]
    have hp : shN 0 z n 1*((n+1)*2^4) ≤ 2^126 := by
      refine (Nat.mul_le_mul (shN_le hz hn 1) (Nat.mul_le_mul_right (2^4) (show n+1 ≤ 20 by omega))).trans (by norm_num)
    rcases poly_f hf hf' hn (hb n hn) (shN_pn hb hn 2) (he (n+1) (by omega)) (shN_pn he (by omega : n < 21) 1) hp (shN_le hz hn 3) _ with h₁ | ⟨x,h₁,hx⟩
    · exact Or.inl h₁
    rcases poly_c hc hc' (he n (by omega)) (shN_pn hb hn 1) (shN_le hz hn 2) (fun y => Pan.polys ⟨f,c⟩ ((List.range' (n+1) N).map (pcL z)) (asc (n+1) N b) (b n) (shN N0 b n 1)
        (asc (n+1+1) N e) (e (n+1)) (e n) (x::F) (y::C) k) with h₂ | ⟨y,h₂,hy⟩
    · exact Or.inl (h₁.trans h₂)
    have h₃ := polys_ok hb he hz N (n+1) (x::F) (y::C) k (by omega)
    rw [shN_one,shN_one,shN_succ] at h₃
    rcases h₃ with h₃ | ⟨p,q,h₃,h₄⟩
    · exact Or.inl (h₁.trans (h₂.trans h₃))
    refine Or.inr ⟨fun i => if i = n then x else p i,fun i => if i = n then y else q i,h₁.trans (h₂.trans (h₃.trans ?_)),fun i a b' => ?_⟩
    · have a₁ : ∀ (g : ℕ → ℕ) (V : ℕ) (l : List ℕ), desc n (N+1) (fun i => if i = n then V else g i)++l = desc (n+1) N g++V::l := fun g V l => by
        rw [desc_low,if_pos rfl,List.append_assoc,desc_congr (g:=g) fun i _ hi => by rw [if_neg (by omega)]]; rfl
      rw [a₁,a₁]
    · dsimp only
      split_ifs with c'
      · subst c'
        refine ⟨⟨hx.1,fun v hv => ?_⟩,⟨hy.1,fun v hv => ?_⟩⟩
        · refine le_of_eq_of_le (congrArg (fun t => |val x v-t*f₀|) ?_) (hx.2 v hv)
          (try dsimp only)
          unfold FC
          rw [shN_val,shN_val]
          have := shN_cast z i 1
          have := shN_cast z i 3
          rw [←shN_cast z i 1,←shN_cast z i 3]; push_cast; ring
        · refine le_of_eq_of_le (congrArg (fun t => |val y v-t*c₀|) ?_) (hy.2 v hv)
          try dsimp only
          unfold PC
          rw [shN_val,←shN_cast z i 2]
      · exact h₄ i (by omega) b'
end PanD
