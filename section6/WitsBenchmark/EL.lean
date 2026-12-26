/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.ELd_M

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
/-! Endpoint matrix, part 21: the polynomials of the cells against their moments. -/
open Finset
namespace Wits.Gaussian.V14.Red.EP
def H39 : Nat := 549755813888
def dP2 (c j : Nat) : P2 := ⟨du (Nat.add (Nat.mul 48 c) j),H39⟩
def eLt (c : Nat) : P2 := ⟨eLp c,eLn c⟩
def eRt (c : Nat) : P2 := ⟨eRp c,eRn c⟩
/-- sum of pairs with forced partial sums -/
def sumP (g : Nat → P2) (n : Nat) (acc : P2) : P2 := Nat.rec (motive := fun _ => P2 → P2) (fun a => a) (fun j ih a => fp (pad2 a (g j)) ih) n acc
def powP (e : P2) (q : Nat) : P2 := Nat.rec (motive := fun _ => P2 → P2) (fun a => a) (fun _ ih a => fp (pmu a e) ih) q ⟨1,0⟩
def atP (e : P2) (q : Nat) : P2 := fp e fun e => fp (c8 e) fun a => fp (powP e q) fun b => pmu a b
def momP (c q : Nat) : P2 := sumP (fun j => psc (mu (Nat.add (Nat.mul 48 c) j)) (atP (dP2 c j) q)) 48 ⟨0,0⟩
def fcN (k : Nat) : Nat := List.getD [1,125,31250,11718750,5859375000,3662109375000,2746582031250000] k 0
/-- coefficient list against moments: unit of `m k` is u 8 S^(4+q0+k) -/
def chkC (m : Nat → P2) (u s q0 : Nat) (L L' : List Nat) : Nat :=
  runN (fun k => bnd (Nat.mul (Nat.mul u (Nat.mul 8 (Nat.pow S (Nat.add 4 (Nat.add q0 k))))) (fcN k)) fun t =>
    nearN (psc (Nat.pow 2 130) (swp (Nat.mul s (odd k)) (m k))) ⟨Nat.mul (List.getD L k 0) t,Nat.mul (List.getD L' k 0) t⟩ t) 7
def U70 : Nat := 1180591620717411303424
def leN (L : List Nat) : Nat := adN L.length 7
def chkD (D : CD) (c s : Nat) : Nat :=
  Nat.add (Nat.add (Nat.add (chkC (momP c) U70 s 0 D.pp D.pn) (chkC (fun k => momP c (Nat.add 1 k)) U70 s 1 D.ap D.an)) (chkC (fun k => momP c (Nat.add 2 k)) U70 s 2 D.bp D.bn))
   (Nat.add (Nat.add (chkC (atP (eLt c)) 1 s 0 D.lp D.ln) (chkC (atP (eRt c)) 1 s 0 D.rp D.rn))
    (Nat.add (Nat.add (Nat.add (adN D.sg (sgt c)) (Nat.add (adN D.elp (eLp c)) (adN D.eln (eLn c)))) (Nat.add (Nat.add (adN D.erp (eRp c)) (adN D.ern (eRn c))) (Bool.rec (motive := fun _ => Nat) (Nat.sub s 0) (Nat.sub 1 s) D.neg)))
      (Nat.add (Nat.add (Nat.sub (Nat.add (Nat.add (eLp c) (eLn c)) (sgt c)) 151182848819) (Nat.sub (Nat.add (Nat.add (eRp c) (eRn c)) (sgt c)) 151182848819))
        (Nat.add (Nat.add (Nat.add (leN D.pp) (leN D.pn)) (Nat.add (leN D.ap) (leN D.an))) (Nat.add (Nat.add (leN D.bp) (leN D.bn)) (Nat.add (Nat.add (leN D.lp) (leN D.ln)) (Nat.add (leN D.rp) (leN D.rn))))))))
noncomputable section
def μr (c : Fin 13) (j : Fin 48) : ℝ := (mu (48*c+j):ℝ)/2^70
def dr (c : Fin 13) (j : Fin 48) : ℝ := (dP2 c j).v/S
def σr (c : Fin 13) : ℝ := (sgt c:ℝ)/S
def eLr (c : Fin 13) : ℝ := (eLt c).v/S
def eRr (c : Fin 13) : ℝ := (eRt c).v/S
def Cr (c : Fin 13) : ℝ := yN (Pn c)
def Mr (c : Fin 13) : ℝ := (Mn c:ℝ)/2^160
theorem sumP_v (g : ℕ → P2) : ∀ n acc, (sumP g n acc).v = acc.v+∑ j ∈ range n, (g j).v
  | 0,acc => by simp [sumP]
  | n+1,acc => by
    have : sumP g (n+1) acc = sumP g n (pad2 acc (g n)) := by change fp _ (sumP g n) = _; rw [fp_eq]
    rw [this,sumP_v g n,pad2_v,sum_range_succ]; ring
theorem powP_v (e : P2) : ∀ q acc, (Nat.rec (motive := fun _ => P2 → P2) (fun a => a) (fun _ ih a => fp (pmu a e) ih) q acc : P2).v = acc.v*e.v^q
  | 0,acc => by simp
  | q+1,acc => by
    change (fp (pmu acc e) (Nat.rec (motive := fun _ => P2 → P2) (fun a => a) (fun _ ih a => fp (pmu a e) ih) q)).v = _
    rw [fp_eq,powP_v e q,pmu_v]; ring
theorem atP_v (e : P2) (q : ℕ) : (atP e q).v = 8*(S:ℝ)^(4+q)*(cc (e.v/S)*(e.v/S)^q) := by
  unfold atP; rw [fp_eq,fp_eq,fp_eq,pmu_v,c8_v]
  have : (powP e q).v = e.v^q := by unfold powP; rw [powP_v]; simp [P2.v]
  have hS := S_pos.ne'
  rw [this,div_pow,pow_add]; field_simp; (try ring)
def mo (c : Fin 13) (q : ℕ) : ℝ := ∑ j, μr c j*(cc (dr c j)*dr c j^q)
theorem momP_v (c : Fin 13) (q : ℕ) : (momP c q).v = 2^70*8*(S:ℝ)^(4+q)*mo c q := by
  unfold momP mo; rw [sumP_v,sum_range]
  have : (⟨0,0⟩:P2).v = 0 := by simp [P2.v]
  rw [this,zero_add,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [psc_v,atP_v]
  have e : mu (Nat.add (Nat.mul 48 c) j) = mu (48*c+j) := rfl
  rw [e]; unfold μr dr; field_simp; (try ring)
theorem hr_real : ∀ L : List ℕ, ∀ m : ℕ, L.length = 7 → (hr L m:ℝ) = ∑ k ∈ range 7, (L.getD k 0:ℝ)*(m:ℝ)^k := by
  intro L m h; rw [hr_sum,h]; push_cast; rfl
/-- a checked coefficient list represents the polynomial -/
theorem chkC_ok {mm : ℕ → P2} {u s q0 : ℕ} {L L' : List ℕ} {σ : ℝ} {ρ : ℕ → ℝ} (hu : 0 < u) (hs : (s = 1 ∧ σ = -1) ∨ (s = 0 ∧ σ = 1)) (hL : leN L = 0) (hL' : leN L' = 0)
    (hm : ∀ k, (mm k).v = u*8*(S:ℝ)^(4+(q0+k))*ρ k) (h : chkC mm u s q0 L L' = 0) (m : ℕ) (hm1 : m ≤ 1100) :
    (poly L L' m).Holds (∑ k ∈ range 7, (σ*((m:ℝ)/125))^k/(k.factorial:ℝ)*ρ k) := by
  have l₁ : L.length = 7 := by unfold leN adN at hL; simp only [Nat.add_eq,Nat.sub_eq] at hL; omega
  have l₂ : L'.length = 7 := by unfold leN adN at hL'; simp only [Nat.add_eq,Nat.sub_eq] at hL'; omega
  have hS := S_pos
  have hu' : (0:ℝ) < u := by exact_mod_cast hu
  have hc (k : ℕ) (hk : k < 7) : |σ^k/(125^k*(k.factorial:ℝ))*ρ k*2^130-((L.getD k 0:ℝ)-L'.getD k 0)| ≤ 1 := by
    have := runN_zero h k hk
    rw [bnd_eq] at this
    have := nearN_ok this
    rw [psc_v,swp_v hs,hm] at this
    have hf : (fcN k:ℝ) = 125^k*(k.factorial:ℝ) := by interval_cases k <;> norm_num [fcN,Nat.factorial]
    have hf0 : (0:ℝ) < 125^k*(k.factorial:ℝ) := by positivity
    set T := Nat.mul (Nat.mul u (Nat.mul 8 (Nat.pow S (Nat.add 4 (Nat.add q0 k))))) (fcN k)
    have eT : (T:ℝ) = u*8*(S:ℝ)^(4+(q0+k))*(125^k*(k.factorial:ℝ)) := by
      change ((u*(8*S^(4+(q0+k)))*fcN k:ℕ):ℝ) = _; push_cast; rw [hf]; ring
    have hT : (0:ℝ) < T := by rw [eT]; positivity
    have hv : (⟨Nat.mul (L.getD k 0) T,Nat.mul (L'.getD k 0) T⟩:P2).v = ((L.getD k 0:ℝ)-L'.getD k 0)*T := by unfold P2.v; push_cast [Nat.mul_eq]; ring
    rw [hv] at this
    have e : ((Nat.pow 2 130:ℕ):ℝ)*(σ^k*(u*8*(S:ℝ)^(4+(q0+k))*ρ k))-((L.getD k 0:ℝ)-L'.getD k 0)*T =
        (σ^k/(125^k*(k.factorial:ℝ))*ρ k*2^130-((L.getD k 0:ℝ)-L'.getD k 0))*T := by
      rw [eT]; push_cast [Nat.pow_eq]; field_simp; (try ring)
    rw [e,abs_mul,abs_of_pos hT] at this
    exact le_of_mul_le_mul_right (by rwa [one_mul]) hT
  unfold poly B3.Holds B3.c
  simp only
  have b₁ := shr90 (hr L m)
  have b₂ := shr90 (hr L' m)
  rw [hr_real L m l₁] at b₁; rw [hr_real L' m l₂] at b₂
  have hd : |(∑ k ∈ range 7, (σ*((m:ℝ)/125))^k/(k.factorial:ℝ)*ρ k)*2^130-(∑ k ∈ range 7, (L.getD k 0:ℝ)*(m:ℝ)^k-∑ k ∈ range 7, (L'.getD k 0:ℝ)*(m:ℝ)^k)| ≤ 2^64 := by
    rw [sum_mul,← sum_sub_distrib,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hmr : (m:ℝ) ≤ 1100 := by exact_mod_cast hm1
    have : ∀ k ∈ range 7, |(σ*((m:ℝ)/125))^k/(k.factorial:ℝ)*ρ k*2^130-((L.getD k 0:ℝ)*(m:ℝ)^k-(L'.getD k 0:ℝ)*(m:ℝ)^k)| ≤ 1*1100^k := by
      intro k hk
      rw [show (σ*((m:ℝ)/125))^k/(k.factorial:ℝ)*ρ k*2^130-((L.getD k 0:ℝ)*(m:ℝ)^k-(L'.getD k 0:ℝ)*(m:ℝ)^k) =
        (σ^k/(125^k*(k.factorial:ℝ))*ρ k*2^130-((L.getD k 0:ℝ)-L'.getD k 0))*(m:ℝ)^k by rw [mul_pow,div_pow]; field_simp; (try ring),abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (m:ℝ)^k)]
      exact mul_le_mul (hc k (mem_range.mp hk)) (pow_le_pow_left₀ (Nat.cast_nonneg _) hmr k) (by positivity) (by norm_num)
    refine (sum_le_sum this).trans ?_
    norm_num [sum_range_succ]
  have eS : (S:ℝ) = 2^130/2^90 := by norm_num [S]
  rw [abs_le] at hd ⊢
  rw [eS]
  constructor
  · norm_num at hd b₁ b₂ ⊢; linarith [hd.1,hd.2,b₁.1,b₁.2,b₂.1,b₂.2]
  · norm_num at hd b₁ b₂ ⊢; linarith [hd.1,hd.2,b₁.1,b₁.2,b₂.1,b₂.2]
theorem Po_mo (c : Fin 13) (x : ℝ) (r : ℕ) : Po μr dr c x r = ∑ k ∈ range 7, x^k/(k.factorial:ℝ)*mo c (r+k) := by
  unfold Po mo Ex
  simp only [mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
  rw [mul_pow,pow_add]; ring
theorem kap_mo (x e : ℝ) : kap x e = ∑ k ∈ range 7, x^k/(k.factorial:ℝ)*(cc e*e^k) := by
  unfold kap Ex; rw [mul_sum]; exact sum_congr rfl fun k _ => by rw [mul_pow]; ring
theorem abs_v (a : P2) : |a.v| ≤ (a.p:ℝ)+a.n := by
  unfold P2.v; have h₁ : (0:ℝ) ≤ a.p := Nat.cast_nonneg _; have h₂ : (0:ℝ) ≤ a.n := Nat.cast_nonneg _
  rw [abs_le]; constructor <;> linarith
theorem adN_zero {a b : ℕ} (h : adN a b = 0) : a = b := by unfold adN at h; simp only [Nat.add_eq,Nat.sub_eq] at h; omega
theorem cd_ok {D : CD} {c : Fin 13} {s : ℕ} {σ : ℝ} (hs : (s = 1 ∧ σ = -1) ∨ (s = 0 ∧ σ = 1)) (h : chkD D c s = 0) : CDok μr dr (σr c) (eLr c) (eRr c) D c σ := by
  unfold chkD at h; simp only [Nat.add_eq,Nat.add_eq_zero] at h
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,⟨h₄,h₅⟩,⟨⟨h₆,h₇,h₈⟩,⟨h₉,h₁₀⟩,h₁₁⟩,⟨h₁₂,h₁₃⟩,⟨⟨l₁,l₂⟩,l₃,l₄⟩,⟨l₅,l₆⟩,⟨l₇,l₈⟩,l₉,l₁₀⟩ := h
  have hU : (U70:ℝ) = 2^70 := by norm_num [U70]
  have hS := S_pos
  have e₁ := adN_zero h₆; have e₂ := adN_zero h₇; have e₃ := adN_zero h₈; have e₄ := adN_zero h₉; have e₅ := adN_zero h₁₀
  have hat (e : P2) (k : ℕ) : (atP e k).v = ((1:ℕ):ℝ)*8*(S:ℝ)^(4+(0+k))*(cc (e.v/S)*(e.v/S)^k) := by rw [atP_v,zero_add]; push_cast; ring
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro m hm; rw [Po_mo]
    exact chkC_ok (ρ:=fun k => mo c (0+k)) (by norm_num [U70]) hs l₁ l₂ (fun k => by simp only [momP_v,hU,zero_add]) h₁ m hm
  · intro m hm; rw [Po_mo]
    exact chkC_ok (ρ:=fun k => mo c (1+k)) (by norm_num [U70]) hs l₃ l₄ (fun k => by simp only [momP_v,hU]) h₂ m hm
  · intro m hm; rw [Po_mo]
    exact chkC_ok (ρ:=fun k => mo c (2+k)) (by norm_num [U70]) hs l₅ l₆ (fun k => by simp only [momP_v,hU]) h₃ m hm
  · intro m hm; rw [kap_mo]
    exact chkC_ok (ρ:=fun k => cc (eLr c)*eLr c^k) (by norm_num) hs l₇ l₈ (fun k => hat (eLt c) k) h₄ m hm
  · intro m hm; rw [kap_mo]
    exact chkC_ok (ρ:=fun k => cc (eRr c)*eRr c^k) (by norm_num) hs l₉ l₁₀ (fun k => hat (eRt c) k) h₅ m hm
  · unfold σr; rw [e₁,div_mul_cancel₀ _ hS.ne']
  · unfold eLr eLt P2.v; rw [e₂,e₃,div_mul_cancel₀ _ hS.ne']
  · unfold eRr eRt P2.v; rw [e₄,e₅,div_mul_cancel₀ _ hS.ne']
  · cases hn : D.neg
    · rw [hn] at h₁₁; have h₁₁ : s-0 = 0 := h₁₁
      rcases hs with h|h
      · omega
      · exact Or.inr ⟨rfl,h.2⟩
    · rw [hn] at h₁₁; have h₁₁ : 1-s = 0 := h₁₁
      rcases hs with h|h
      · exact Or.inl ⟨rfl,h.2⟩
      · omega
  · have : eLp c+eLn c+sgt c ≤ 151182848819 := Nat.sub_eq_zero_iff_le.mp h₁₂
    have this : (eLp c:ℝ)+eLn c+sgt c ≤ 151182848819 := by exact_mod_cast this
    have ha := abs_v (eLt c)
    unfold eLr σr; rw [abs_div,abs_of_pos hS,← add_div,div_le_iff₀ hS]
    change |(eLt c).v| ≤ (eLp c:ℝ)+eLn c at ha
    norm_num [S]; linarith
  · have : eRp c+eRn c+sgt c ≤ 151182848819 := Nat.sub_eq_zero_iff_le.mp h₁₃
    have this : (eRp c:ℝ)+eRn c+sgt c ≤ 151182848819 := by exact_mod_cast this
    have ha := abs_v (eRt c)
    unfold eRr σr; rw [abs_div,abs_of_pos hS,← add_div,div_le_iff₀ hS]
    change |(eRt c).v| ≤ (eRp c:ℝ)+eRn c at ha
    norm_num [S]; linarith
end
theorem cdok0p : CDok μr dr (σr 0) (eLr 0) (eRr 0) cd0p 0 (1) := cd_ok (s:=0) (by norm_num) (by decide +kernel)
theorem cdok0n : CDok μr dr (σr 0) (eLr 0) (eRr 0) cd0n 0 (-1) := cd_ok (s:=1) (by norm_num) (by decide +kernel)
theorem cdok1p : CDok μr dr (σr 1) (eLr 1) (eRr 1) cd1p 1 (1) := cd_ok (s:=0) (by norm_num) (by decide +kernel)
theorem cdok1n : CDok μr dr (σr 1) (eLr 1) (eRr 1) cd1n 1 (-1) := cd_ok (s:=1) (by norm_num) (by decide +kernel)
theorem cdok2p : CDok μr dr (σr 2) (eLr 2) (eRr 2) cd2p 2 (1) := cd_ok (s:=0) (by norm_num) (by decide +kernel)
theorem cdok2n : CDok μr dr (σr 2) (eLr 2) (eRr 2) cd2n 2 (-1) := cd_ok (s:=1) (by norm_num) (by decide +kernel)
theorem cdok3p : CDok μr dr (σr 3) (eLr 3) (eRr 3) cd3p 3 (1) := cd_ok (s:=0) (by norm_num) (by decide +kernel)
theorem cdok3n : CDok μr dr (σr 3) (eLr 3) (eRr 3) cd3n 3 (-1) := cd_ok (s:=1) (by norm_num) (by decide +kernel)
theorem cdok4p : CDok μr dr (σr 4) (eLr 4) (eRr 4) cd4p 4 (1) := cd_ok (s:=0) (by norm_num) (by decide +kernel)
theorem cdok4n : CDok μr dr (σr 4) (eLr 4) (eRr 4) cd4n 4 (-1) := cd_ok (s:=1) (by norm_num) (by decide +kernel)
theorem cdok5p : CDok μr dr (σr 5) (eLr 5) (eRr 5) cd5p 5 (1) := cd_ok (s:=0) (by norm_num) (by decide +kernel)
theorem cdok5n : CDok μr dr (σr 5) (eLr 5) (eRr 5) cd5n 5 (-1) := cd_ok (s:=1) (by norm_num) (by decide +kernel)
theorem cdok6p : CDok μr dr (σr 6) (eLr 6) (eRr 6) cd6p 6 (1) := cd_ok (s:=0) (by norm_num) (by decide +kernel)
theorem cdok6n : CDok μr dr (σr 6) (eLr 6) (eRr 6) cd6n 6 (-1) := cd_ok (s:=1) (by norm_num) (by decide +kernel)
theorem cdok7p : CDok μr dr (σr 7) (eLr 7) (eRr 7) cd7p 7 (1) := cd_ok (s:=0) (by norm_num) (by decide +kernel)
theorem cdok7n : CDok μr dr (σr 7) (eLr 7) (eRr 7) cd7n 7 (-1) := cd_ok (s:=1) (by norm_num) (by decide +kernel)
theorem cdok8p : CDok μr dr (σr 8) (eLr 8) (eRr 8) cd8p 8 (1) := cd_ok (s:=0) (by norm_num) (by decide +kernel)
theorem cdok8n : CDok μr dr (σr 8) (eLr 8) (eRr 8) cd8n 8 (-1) := cd_ok (s:=1) (by norm_num) (by decide +kernel)
theorem cdok9p : CDok μr dr (σr 9) (eLr 9) (eRr 9) cd9p 9 (1) := cd_ok (s:=0) (by norm_num) (by decide +kernel)
theorem cdok9n : CDok μr dr (σr 9) (eLr 9) (eRr 9) cd9n 9 (-1) := cd_ok (s:=1) (by norm_num) (by decide +kernel)
theorem cdok10p : CDok μr dr (σr 10) (eLr 10) (eRr 10) cd10p 10 (1) := cd_ok (s:=0) (by norm_num) (by decide +kernel)
theorem cdok10n : CDok μr dr (σr 10) (eLr 10) (eRr 10) cd10n 10 (-1) := cd_ok (s:=1) (by norm_num) (by decide +kernel)
theorem cdok11p : CDok μr dr (σr 11) (eLr 11) (eRr 11) cd11p 11 (1) := cd_ok (s:=0) (by norm_num) (by decide +kernel)
theorem cdok11n : CDok μr dr (σr 11) (eLr 11) (eRr 11) cd11n 11 (-1) := cd_ok (s:=1) (by norm_num) (by decide +kernel)
theorem cdok12p : CDok μr dr (σr 12) (eLr 12) (eRr 12) cd12p 12 (1) := cd_ok (s:=0) (by norm_num) (by decide +kernel)
theorem cdok12n : CDok μr dr (σr 12) (eLr 12) (eRr 12) cd12n 12 (-1) := cd_ok (s:=1) (by norm_num) (by decide +kernel)

end Wits.Gaussian.V14.Red.EP
