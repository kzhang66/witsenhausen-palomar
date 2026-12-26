/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.C0_M
public import WitsBenchmark.PL0

@[expose] public section

/-! Lane B, part 0: numbers as lists of digits; `stretch`, `trans` and the cuts of a block. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
namespace Pan
open Finset
variable {w : ℕ}
theorem land_def (a b : ℕ) : Nat.land a b = a &&& b := rfl
theorem sub_def (a b : ℕ) : Nat.sub a b = a-b := rfl

theorem pf_sum (n : ℕ) : ∀ f : ℕ → ℕ, pf w n f = ∑ k ∈ Finset.range n, f k*2^(w*k) := by
  induction n with
  | zero => intro f; rfl
  | succ n ih =>
    intro f; rw [pf,ih,sum_range_succ',mul_sum,add_comm]
    congr 1
    · exact sum_congr rfl fun k _ => by rw [show w*(k+1) = w+w*k by ring,pow_add]; ring
    · simp
theorem pf_add (n : ℕ) (f g : ℕ → ℕ) : pf w n (fun k => f k+g k) = pf w n f+pf w n g := by
  simp only [pf_sum,add_mul,sum_add_distrib]
theorem pf_lt (n : ℕ) : ∀ {f : ℕ → ℕ}, (∀ k < n, f k < 2^w) → pf w n f < 2^(w*n) := by
  induction n with
  | zero => intro f _; simp [pf]
  | succ n ih =>
    intro f h; rw [pf,show w*(n+1) = w+w*n by ring,pow_add]
    have h₁ := h 0 (by omega)
    have h₂ := ih (f:=fun k => f (k+1)) fun k hk => h (k+1) (by omega)
    calc _ < 2^w+2^w*pf w n (fun k => f (k+1)) := by omega
      _ = 2^w*(pf w n (fun k => f (k+1))+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h₂
/-- every number is the list of its digits -/
theorem mod_digits (n : ℕ) : ∀ y : ℕ, y%2^(w*n) = pf w n (fun j => y/2^(w*j)%2^w) := by
  induction n with
  | zero => intro y; simp [pf,Nat.mod_one]
  | succ n ih =>
    intro y; rw [pf,show w*(n+1) = w+w*n by ring,pow_add,Nat.mod_mul]
    simp only [mul_zero,pow_zero,Nat.div_one]
    rw [ih]
    congr 2
    exact pf_congr fun k _ => by rw [Nat.div_div_eq_div_mul,←pow_add,show w+w*k = w*(k+1) by ring]
theorem pf_digit {n : ℕ} {f : ℕ → ℕ} (h : ∀ k < n, f k < 2^w) (j : ℕ) : pf w n f/2^(w*j)%2^w = if j < n then f j else 0 := by
  split_ifs with hj
  · have e := mod_digits (w:=w) n (pf w n f)
    rw [Nat.mod_eq_of_lt (pf_lt n h)] at e
    exact (pf_inj h (fun k _ => Nat.mod_lt _ (by positivity)) e j hj).symm
  · rw [Nat.div_eq_of_lt,Nat.zero_mod]
    exact (pf_lt n h).trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (by omega)))
theorem pf_pair (W : ℕ) (n : ℕ) : ∀ u : ℕ → ℕ, pf (2*W) n (fun b => u (2*b)+2^W*u (2*b+1)) = pf W (2*n) u := by
  induction n with
  | zero => intro u; rfl
  | succ n ih =>
    intro u; rw [show 2*(n+1) = 2*n+1+1 by ring,pf,pf,pf,show pf (2*W) n (fun k => u (2*(k+1))+2^W*u (2*(k+1)+1)) = pf W (2*n) (fun k => u (k+1+1)) from
      (ih fun k => u (k+1+1)),two_mul W,pow_add]
    ring
theorem rept_eq (d : ℕ) : ∀ w a : ℕ, rept d w a = pf w (2^d) (fun _ => a) := by
  induction d with
  | zero => intro w a; simp [pf]; rfl
  | succ d ih =>
    intro w a
    have e : rept (d+1) w a = fc (Nat.add a (Nat.shiftLeft a w)) fun a => rept d (Nat.shiftLeft w 1) a := rfl
    rw [e,fc_eq,ih,pow_succ,mul_comm (2^d) 2,←pf_pair]
    show pf (w<<<1) _ (fun _ => a+a<<<w) = _
    rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,pow_one,mul_comm w 2,mul_comm a]
theorem ones_eq (n s g : ℕ) : ones n s g = pf s (2^n) (fun _ => 2^g-1) := by
  have : ones n s g = rept n s (Nat.pred (Nat.shiftLeft 1 g)) := rfl
  rw [this,rept_eq,show Nat.pred (Nat.shiftLeft 1 g) = 1<<<g-1 from rfl,Nat.shiftLeft_eq,one_mul]

/-- the step of `stretch` -/
noncomputable def stp (e w d : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun x => x) (fun j ih x =>
    (fun y => ih (Nat.add y (Nat.shiftLeft (Nat.sub x y) (Nat.mul e (Nat.shiftLeft w j)))))
      (Nat.land x (ones (Nat.sub d (Nat.succ j)) (Nat.mul (Nat.succ e) (Nat.shiftLeft w (Nat.succ j))) (Nat.shiftLeft w j))))
theorem stretch_stp (e w d x : ℕ) : stretch e w d x = stp e w d d x := rfl
theorem stp_ok {e d : ℕ} (he : 1 ≤ e) {f : ℕ → ℕ} (hf : ∀ k, f k < 2^w) : ∀ i ≤ d,
    stp e w d i (pf ((e+1)*(w*2^i)) (2^(d-i)) (fun b => pf w (2^i) (fun j => f (2^i*b+j)))) = pf ((e+1)*w) (2^d) f := by
  intro i; induction i with
  | zero => intro _; show pf _ _ _ = _; simp [pf]
  | succ i ih =>
    intro hi
    obtain ⟨n,rfl⟩ : ∃ n, d = n+(i+1) := ⟨d-(i+1),by omega⟩
    rw [show n+(i+1)-(i+1) = n by omega]
    have hih := ih (by omega)
    rw [show n+(i+1)-i = n+1 by omega,pow_succ,mul_comm (2^n) 2,←pf_pair] at hih
    set g := w*2^i with hg
    set lo : ℕ → ℕ := fun b => pf w (2^i) (fun j => f (2^i*(2*b)+j)) with hlo
    set hi' : ℕ → ℕ := fun b => pf w (2^i) (fun j => f (2^i*(2*b+1)+j)) with hhi
    have hl : ∀ b, lo b < 2^g := fun b => pf_lt _ fun k _ => hf _
    have hh : ∀ b, hi' b < 2^g := fun b => pf_lt _ fun k _ => hf _
    have hp : ∀ b, pf w (2^(i+1)) (fun j => f (2^(i+1)*b+j)) = lo b+2^g*hi' b := by
      intro b
      rw [pow_succ,show 2^i*2 = 2^i+2^i by ring,pf_split]
      refine congrArg₂ _ (pf_congr fun k _ => by congr 1; ring) (congrArg _ (pf_congr fun k _ => by congr 1; ring))
    have hW : (e+1)*(w*2^(i+1)) = 2*((e+1)*g) := by rw [hg]; ring
    have hWg : 2*g ≤ 2*((e+1)*g) := by nlinarith [Nat.zero_le g,Nat.zero_le (e*g)]
    have hsum : ∀ b, lo b+2^g*hi' b < 2^(2*((e+1)*g)) := fun b =>
      lt_of_lt_of_le (by
        have h₁ := hl b; have h₂ := hh b
        calc lo b+2^g*hi' b < 2^g+2^g*hi' b := by omega
          _ = 2^g*(hi' b+1) := by ring
          _ ≤ 2^g*2^g := Nat.mul_le_mul_left _ h₂
          _ = 2^(2*g) := by rw [two_mul,pow_add]) (Nat.pow_le_pow_right (by norm_num) hWg)
    simp only [hp]
    show stp e w _ i (Nat.add _ (Nat.shiftLeft (Nat.sub _ _) (Nat.mul e (Nat.shiftLeft w i)))) = _
    rw [←hih]
    congr 1
    have ew : Nat.shiftLeft w i = g := by rw [hg]; exact Nat.shiftLeft_eq _ _
    have ew' : Nat.mul (Nat.succ e) (Nat.shiftLeft w (Nat.succ i)) = 2*((e+1)*g) := by
      rw [show Nat.shiftLeft w (Nat.succ i) = w*2^(i+1) from Nat.shiftLeft_eq _ _,←hW]; rfl
    rw [show Nat.sub (n+(i+1)) (Nat.succ i) = n from by show n+(i+1)-(i+1) = n; omega,ew,ew',ones_eq,hW]
    have hy : Nat.land (pf (2*((e+1)*g)) (2^n) (fun b => lo b+2^g*hi' b)) (pf (2*((e+1)*g)) (2^n) (fun _ => 2^g-1)) =
        pf (2*((e+1)*g)) (2^n) lo := by
      rw [land_def,pf_land (fun k _ => hsum k) (fun k _ => lt_of_lt_of_le (Nat.sub_lt (by positivity) (by norm_num))
        (Nat.pow_le_pow_right (by norm_num) (by nlinarith [Nat.zero_le (e*g)])))]
      refine pf_congr fun k _ => ?_
      rw [Nat.and_two_pow_sub_one_eq_mod,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hl k)]
    rw [hy]
    have hs : Nat.sub (pf (2*((e+1)*g)) (2^n) (fun b => lo b+2^g*hi' b)) (pf (2*((e+1)*g)) (2^n) lo) = 2^g*pf (2*((e+1)*g)) (2^n) hi' := by
      rw [sub_def,pf_add,Nat.add_sub_cancel_left,pf_mul]
    rw [hs]
    show _+(_<<<(e*g)) = _
    rw [Nat.shiftLeft_eq,pf_add,pf_mul]
    rw [show (e+1)*g = e*g+g by ring,pow_add]
    ring
theorem stretch_ok {e : ℕ} (he : 1 ≤ e) {d : ℕ} {f : ℕ → ℕ} (hf : ∀ k < 2^d, f k < 2^w) : stretch e w d (pf w (2^d) f) = pf ((e+1)*w) (2^d) f := by
  set f' : ℕ → ℕ := fun k => if k < 2^d then f k else 0 with h'
  have e₁ : ∀ W, pf W (2^d) f = pf W (2^d) f' := fun W => pf_congr fun k hk => by rw [h']; simp only [if_pos hk]
  have h := stp_ok (e:=e) (w:=w) (d:=d) he (f:=f') (fun k => by rw [h']; (try dsimp only); split_ifs with hk; exacts [hf k hk,by positivity]) d le_rfl
  rw [e₁,e₁,stretch_stp,←h,Nat.sub_self,pow_zero]
  simp [pf]

/-- a list given by a function -/
def tab {α : Type} (n : ℕ) (F : ℕ → α) : List α := (List.range n).map F
theorem tab_succ {α : Type} (n : ℕ) (F : ℕ → α) : tab (n+1) F = F 0::tab n (fun k => F (k+1)) := by
  rw [tab,List.range_succ_eq_map,List.map_cons,List.map_map]; rfl
theorem tab_congr {α : Type} {n : ℕ} {F G : ℕ → α} (h : ∀ k < n, F k = G k) : tab n F = tab n G :=
  List.map_congr_left fun k hk => h k (List.mem_range.mp hk)
theorem pairs_cons (w d a b : ℕ) (l : List ℕ) : pairs w d (a::b::l) = (stretch 1 w d a+(stretch 1 w d b)<<<w)::pairs w d l := rfl
theorem pairs_ok {d : ℕ} (n : ℕ) : ∀ {F : ℕ → ℕ → ℕ}, (∀ k < 2*n, ∀ j < 2^d, F k j < 2^w) →
    pairs w d (tab (2*n) fun k => pf w (2^d) (F k)) = tab n fun k => pf (2*w) (2^d) (fun j => F (2*k) j+2^w*F (2*k+1) j) := by
  induction n with
  | zero => intro F _; rfl
  | succ n ih =>
    intro F h
    rw [show 2*(n+1) = 2*n+1+1 by ring,tab_succ,tab_succ,pairs_cons,tab_succ,ih (F:=fun k => F (k+1+1)) fun k hk j hj => h _ (by omega) j hj,
      stretch_ok le_rfl (h 0 (by omega)),stretch_ok le_rfl (h 1 (by omega)),Nat.shiftLeft_eq,pf_add,pf_mul]
    refine congrArg₂ _ ?_ (tab_congr fun k _ => pf_congr fun j _ => rfl)
    simp only [mul_zero,zero_add]; ring
theorem triple_cons (w d a : ℕ) (l : List ℕ) : triple w d (a::l) = stretch 2 w d a+(triple w d l)<<<w := rfl
theorem triple_ok {d : ℕ} (n : ℕ) : ∀ {F : ℕ → ℕ → ℕ}, (∀ k < n, ∀ j < 2^d, F k j < 2^w) →
    triple w d (tab n fun k => pf w (2^d) (F k)) = pf (3*w) (2^d) (fun j => pf w n (fun k => F k j)) := by
  induction n with
  | zero => intro F _; exact (pf_zero fun _ _ => rfl).symm
  | succ n ih =>
    intro F h
    rw [tab_succ,triple_cons,ih (F:=fun k => F (k+1)) fun k hk j hj => h _ (by omega) j hj,stretch_ok (by norm_num) (h 0 (by omega)),Nat.shiftLeft_eq]
    simp only [pf]
    rw [pf_add,pf_mul]; ring
theorem pair_lt {W a b : ℕ} (ha : a < 2^W) (hb : b < 2^W) : a+2^W*b < 2^(2*W) := by
  calc a+2^W*b < 2^W+2^W*b := by omega
    _ = 2^W*(b+1) := by ring
    _ ≤ 2^W*2^W := Nat.mul_le_mul_left _ hb
    _ = 2^(2*W) := by rw [two_mul,pow_add]
/-- **24 columns to rows** -/
theorem trans_ok {d : ℕ} {F : ℕ → ℕ → ℕ} (h : ∀ k < 24, ∀ j < 2^d, F k j < 2^256) :
    trans d (tab 24 fun k => pf 256 (2^d) (F k)) = pf 6144 (2^d) (fun j => pf 256 24 (fun k => F k j)) := by
  show triple 2048 d (pairs 1024 d (pairs 512 d (pairs 256 d _))) = _
  have h₁ := h
  rw [show 24 = 2*12 from rfl,pairs_ok 12 h]
  have h₂ : ∀ k < 2*6, ∀ j < 2^d, F (2*k) j+2^256*F (2*k+1) j < 2^512 := fun k hk j hj => pair_lt (W:=256) (h _ (by omega) j hj) (h _ (by omega) j hj)
  rw [show 2*256 = 512 from rfl,show 12 = 2*6 from rfl,pairs_ok 6 h₂]
  have h₃ : ∀ k < 2*3, ∀ j < 2^d, F (2*(2*k)) j+2^256*F (2*(2*k)+1) j+2^512*(F (2*(2*k+1)) j+2^256*F (2*(2*k+1)+1) j) < 2^1024 := fun k hk j hj =>
    pair_lt (W:=512) (h₂ (2*k) (by omega) j hj) (h₂ (2*k+1) (by omega) j hj)
  rw [show 2*512 = 1024 from rfl,show 6 = 2*3 from rfl,pairs_ok 3 h₃]
  have h₄ : ∀ k < 3, ∀ j < 2^d, _ < 2^2048 := fun k hk j hj => pair_lt (W:=1024) (h₃ (2*k) (by omega) j hj) (h₃ (2*k+1) (by omega) j hj)
  rw [show 2*1024 = 2048 from rfl,triple_ok 3 h₄]
  refine pf_congr fun j _ => ?_
  have e₁ := pf_pair 256 12 (fun k => F k j)
  have e₂ := pf_pair 512 6 (fun k => F (2*k) j+2^256*F (2*k+1) j)
  have e₃ := pf_pair 1024 3 (fun k => F (2*(2*k)) j+2^256*F (2*(2*k)+1) j+2^512*(F (2*(2*k+1)) j+2^256*F (2*(2*k+1)+1) j))
  exact e₃.trans (e₂.trans e₁)
end Pan
