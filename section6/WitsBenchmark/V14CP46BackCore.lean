/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewAtlasSpeed
public import WitsBenchmark.V14SavingOuterGateRows
public import WitsBenchmark.V14OuterGapRaw

@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.BackProof
open Wits.Gaussian.V14.Outer.Gap
open GateCount (block)
open Quick (Bill)
set_option maxHeartbeats 60000000
set_option maxRecDepth 65000
set_option Elab.async false
variable {s j a A b x h t l u f z d g n m : ℕ}

def tilt (l t : ℕ) := (5*(l+12)*(5*(l+12)-4*t)+3)/4
def width (b : ℕ) := if b=7 then 108 else if b=10 then 146 else if b=8 then 100 else 76
def origin (s : ℕ) := 400 + 10*s
def Certified (i l z : ℕ) : Prop :=
  below (frac (1000+z) 1000 * hiM l * hiH i * fall i l) (Calc.k 25)

instance (i l z : ℕ) : Decidable (Certified i l z) := by
  unfold Certified below
  infer_instance
def odds (z l t : ℕ) := z * ar (tilt l t) / 1000
def share (z l t : ℕ) := odds z l t * unit / (unit+odds z l t)
def count (l : ℕ) := min 520 ((5*l-415)/2)
def atom (z l t : ℕ) : ℕ :=
  3989 * ar ((t+1)^2) * share z (l-10) t / (1000000*unit)
def sumFee (z b l u : ℕ) := block (fun v => atom z (u+b) v) (80+count (l+b))
def bonus (h : ℕ) := if h < 120 then 102 else 0

def Enough (t z b l u h d g : ℕ) : Prop :=
  let H := 4*(t^2+250000)
  let C := sumFee z b l u
  d+g+20 ≤ 40*l+bonus h ∧ g+10*(h+1) ≤ 50*l+bonus h ∧
  (H*(unit+C) ≤ 25*C*(d+g)^2 ∨ unit*d ≤ C*g ∧ unit*H ≤ 25*(unit*d^2+C*g^2))

instance (t z b l u h d g : ℕ) : Decidable (Enough t z b l u h d g) := by
  unfold Enough
  infer_instance
def Section (a x b t l u h z d g : ℕ) : Prop :=
  width b < origin a ∧ 0 < z ∧
    Certified (25*(origin a-width b)) (25*(origin a+x)) z ∧ Enough t z b l u h d g

instance (a x b t l u h z d g : ℕ) : Decidable (Section a x b t l u h z d g) := by
  unfold Section
  infer_instance
def Window (a A b x h t : ℕ) : Prop :=
  ∀ s, a ≤ s → s ≤ A → ∀ j, x ≤ j → j ≤ h → ∃ m n, Bill s b j m n t

theorem window (left right : ℕ → ℕ → ℕ)
    (hc : ∀ s : Fin (A+1-a), ∀ j : Fin (h+1-x),
      Bill (a+s.val) b (x+j.val) (left (a+s.val) (x+j.val)) (right (a+s.val) (x+j.val)) t) :
    Window a A b x h t := by
  intro s hs hs' j hj hj'
  have he := hc ⟨s-a,by omega⟩ ⟨j-x,by omega⟩
  simp only [Nat.add_sub_of_le hs,Nat.add_sub_of_le hj] at he
  exact ⟨_,_,he⟩

theorem windowJ (hf : Window a A b x f t) (hg : Window a A b (f+1) h t) :
    Window a A b x h t := by
  intro s hs hs' j hj hj'
  rcases le_or_gt j f with hh|hh
  · exact hf s hs hs' j hj hh
  exact hg s hs hs' j hh hj'

theorem windowS (hf : Window a f b x h t) (hg : Window (f+1) A b x h t) :
    Window a A b x h t := by
  intro s hs hs' j hj hj'
  rcases le_or_gt s f with hh|hh
  · exact hf s hs hh j hj hj'
  exact hg s hh hs' j hj hj'

def Branch (a x b t h l u : ℕ) : Prop :=
  ∀ i, l ≤ i → i ≤ u → ∃ L U z d g, 101 ≤ L ∧ L ≤ i ∧ i ≤ U ∧ Section a x b t L U h z d g

theorem leaf (hl : 101 ≤ l) (hv : Section a x b t l u h z d g) : Branch a x b t h l u :=
  fun _ hi hi' => ⟨l,u,z,d,g,hl,hi,hi',hv⟩

theorem join (hp : Branch a x b t h l f) (hq : Branch a x b t h (f+1) u) : Branch a x b t h l u := by
  intro i hi hi'
  rcases le_or_gt i f with he|he
  · exact hp i hi he
  exact hq i he hi'
theorem stripe (left right : ℕ → ℕ → ℕ)
    (hc : ∀ u : Fin (h+1-x), Calc.Quick.Verify s b (x+u.val) (left s (x+u.val)) (right s (x+u.val)) t) :
    Window s s b x h t := by
  refine window left right ?_
  intro si ji
  have he : s+si.val=s := by omega
  rw [he]
  exact Calc.Quick.verified (hc ji)

def Cover (a A b x h n : ℕ) : Prop :=
  ∀ s, a ≤ s → s ≤ A → ∀ j, x ≤ j → j ≤ h → ∀ i, 101 ≤ i → i ≤ j+n →
    ∃ x₀ h₀ t m n' l u z d g, x₀ ≤ j ∧ j ≤ h₀ ∧ 101 ≤ l ∧ l ≤ i ∧ i ≤ u ∧
      Bill s b j m n' t ∧ Section a x₀ b t l u h₀ z d g

theorem cover (hw : Window a A b x h t) (hc : Branch a x b t h 101 (h+n)) :
    Cover a A b x h n := by
  intro s hs hs' j hj hj' i hi hi'
  obtain ⟨m,n',hb⟩ := hw s hs hs' j hj hj'
  obtain ⟨l,u,z,d,g,hl,hu,hv,he⟩ := hc i hi (by omega)
  exact ⟨x,h,t,m,n',l,u,z,d,g,hj,hj',hl,hu,hv,hb,he⟩

theorem merge (hp : Cover a A b x f n) (hq : Cover a A b (f+1) h n) :
    Cover a A b x h n := by
  intro s hs hs' j hj hj'
  rcases le_or_gt j f with he|he
  · exact hp s hs hs' j hj he
  exact hq s hs hs' j he hj'

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.BackProof
