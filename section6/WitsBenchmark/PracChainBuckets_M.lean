/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PracChainIntegerTests

@[expose] public section

/-! ### PracChainBuckets -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Chain
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table Route Marked Location Cutoff
variable {p : Parameters} {u v : Vertex} {P : Program} {S : Finset ℝ} {V : ℝ → Vertex}

variable {D : Vertex → ℤ} {u' v' : Vertex}

def sameBucket (u v : Vertex) := coord u=coord v ∧ (green u ↔ green v)
theorem same_bucket_refl (v : Vertex) : sameBucket v v := ⟨rfl,Iff.rfl⟩

theorem target_invariant (hu : sameBucket u u') (hv : sameBucket v v') :
    edgeTarget u v=edgeTarget u' v' := by
  classical
  have same {A B : Prop} [Decidable A] [Decidable B] (x y : ℤ) (he : A ↔ B) :
      (if A then x else y) = (if B then x else y) := by split_ifs <;> tauto
  have gg : green u ∧ green v ↔ green u' ∧ green v' := and_congr hu.2 hv.2
  have eg (W : Marked.Band) : gate W u v = gate W u' v' := by
    unfold gate
    rw [hu.1,hv.1,same _ _ gg]
  have ea : outerA u v = outerA u' v' := by
    apply same
    rw [hu.2,hu.1,hv.1]
  have eb : outerB u v = outerB u' v' := by
    apply same
    rw [hu.2,hu.1,hv.1]
  rw [edgeTarget,edgeTarget,eg,eg,ea,eb]

theorem long_group (hu : sameBucket u u') (hv : sameBucket v v')
    {a b : ℤ} (ha : a ≤ left100 D u) (hb : b ≤ right100 D v)
    (hc : b ≤ reverse100 D v - 100*edgeTarget u' v')
    (hz : 0 ≤ a + b) : bigTest D u v := by
  unfold bigTest
  rw [target_invariant hu hv]
  exact hz.trans (add_le_add ha (le_min hb hc))

def endpoints (D : Vertex → ℤ) (u v w : Vertex) :=
  0 ≤ left100 D u + min (right100 D v) (reverse100 D w - 100*edgeTarget u v)

theorem compare_ends (hp : sameBucket u u') (hq : sameBucket v v') {w : Vertex}
    (ha : left100 D u' ≤ left100 D u)
    (hb : right100 D v' ≤ right100 D v)
    (hc : reverse100 D w ≤ reverse100 D v)
    (he : endpoints D u' v' w) : bigTest D u v := by
  unfold bigTest
  rw [target_invariant hp hq]
  apply le_trans he
  exact add_le_add ha (min_le_min hb (sub_le_sub_right hc _))

theorem endpoints_iff (hh : 200 ≤ coord v-coord u) {w : Vertex}
    (hs : sameBucket v w) (hb : ∀ u v, 200 ≤ coord v-coord u → bigTest D u v) :
    endpoints D u v w := by
  have hv := hb u v hh
  have hw := hb u w (by rwa [← hs.1])
  unfold bigTest at hv hw
  rw [← target_invariant (same_bucket_refl u) hs] at hw
  unfold endpoints
  omega

end Wits.Gaussian.Local.Chain
end
end

/-! ### PracChainMonotone -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Chain
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table Route Marked Location Cutoff
variable {p : Parameters} {u v : Vertex} {P : Program} {S : Finset ℝ} {V : ℝ → Vertex}

theorem rising_bill (s : ℕ) {x y z w : ℕ} (h1 : y ≤ x) (h2 : w ≤ z)
    (hx : x ≤ z) (hy : y ≤ w) :
    payment (tableList s) x y ≤ payment (tableList s) z w := by
  rw [← Int.ofNat_le,bill_formula s h1,bill_formula s h2]
  apply price_mono (prepared_good s) _ _ (by exact_mod_cast hx) (by exact_mod_cast hy)
  · have hh : (y:ℝ) ≤ x := by exact_mod_cast h1
    rw [max_eq_left hh,min_eq_right hh];exact band_fits h1
  have hh : (w:ℝ) ≤ z := by exact_mod_cast h2
  rw [max_eq_left hh,min_eq_right hh];exact band_fits h2

theorem rising_gg (s : ℕ) {x y z w : ℕ} (hx : x ≤ z) (hy : y ≤ w) :
    Route.charge (tableList s) x y ≤ Route.charge (tableList s) z w :=
  rising_bill s min_le_max min_le_max (max_le_max hx hy) (min_le_min hx hy)

theorem rising_mix (U : Finset ℤ) (i j : ℤ) (r s : ℕ) :
    Monotone (mixedPrice U i j r s) := by
  intro x y h
  unfold mixedPrice
  exact Nat.add_le_add_left (mixed_mono _ _ h) _

def virtualFee (u v : Vertex) (x y : ℕ) : ℕ :=
  let s := (coord v-coord u).toNat
  match u.kind,v.kind with
  | .coarse i,.coarse j => twoD u v i j
  | .fine _ _,.coarse j => mixedPrice (betweenSet u v) (coord u) (coord v) (16+j.val) s x
  | .coarse i,.fine _ _ => mixedPrice (betweenSet u v) (coord v) (coord u) (16+i.val) s y
  | .fine _ _,.fine _ _ => baseline (betweenSet u v) 45000000 + Route.charge (tableList s) x y

theorem fee_at_key (u v : Vertex) :
    virtualFee u v (massKey u) (massKey v) = shortFee u v := by
  unfold virtualFee shortFee
  cases u.kind <;> cases v.kind <;> rfl

theorem rising_fee (u v : Vertex) {x y z w : ℕ} (hx : x ≤ z) (hy : y ≤ w) :
    virtualFee u v x y ≤ virtualFee u v z w := by
  unfold virtualFee
  cases u.kind <;> cases v.kind
  · exact le_rfl
  · exact rising_mix _ _ _ _ _ hy
  · exact rising_mix _ _ _ _ _ hx
  exact Nat.add_le_add_left (rising_gg _ hx hy) _

end Wits.Gaussian.Local.Chain
end
end
