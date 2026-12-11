import SurfaceConcordance.SumHomology

/-! Directed exhaustion in singular H₂. Only the compactness of singular chain
supports and of supports of bounding chains enters externally. The colimit
statement below includes its universal property for arbitrary target groups. -/
noncomputable section
namespace SurfaceConcordance
open Sum Set Topology
universe u
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Finite support of integral singular chains and of a filling. In the second
clause the entire image of the given compact domain can be retained. -/
axiom External.compact_carriers {X : Type u} [TopologicalSpace X] :
    (∀ z : H₂ X, ∃ K : Set X, IsCompact K ∧ ∃ a : H₂ K, hm (inclusion K) a = z) ∧
    (∀ (Y : Type u) [TopologicalSpace Y] [CompactSpace Y] (f : C(Y,X)) (a : H₂ Y),
      hm f a = 0 → ∃ (K : Set X), IsCompact K ∧ ∃ h : range f ⊆ K, hm (submap h) a = 0)

namespace Sum
variable {X : Type u} [TopologicalSpace X] {I : Type u} [Preorder I]
  {U V : Set X}

def restrictTo (h : U ⊆ V) : C(U,V) :=
  ⟨fun x => ⟨x.val,h x.property⟩,continuous_subtype_val.subtype_mk _⟩

theorem transfer_inclusion (h : U ⊆ V) (a : H₂ U) :
    hm (inclusion V) (hm (restrictTo h) a) = hm (inclusion U) a :=
  (hm_comp_apply (restrictTo h) (inclusion V) a).symm

variable (R : I → Set X) (dir : ∀ i j : I, ∃ k, i ≤ k ∧ j ≤ k) (mono : Monotone R)
    (exhaust : ∀ K : Set X, IsCompact K → ∃ i, K ⊆ R i)

include exhaust in
theorem eventually_represented (z : H₂ X) : ∃ i, ∃ a : H₂ (R i), hm (inclusion (R i)) a = z := by
  obtain ⟨K,c,a,rfl⟩ := (External.compact_carriers (X:=X)).1 z
  obtain ⟨i,h⟩ := exhaust K c
  exact ⟨i,hm (restrictTo h) a,transfer_inclusion h a⟩

include dir mono exhaust in
theorem eventually_zero (i : I) (a : H₂ (R i)) (h : hm (inclusion (R i)) a = 0) :
    ∃ j, ∃ hij : i ≤ j, hm (restrictTo (mono hij)) a = 0 := by
  obtain ⟨K,c,y,rfl⟩ := (External.compact_carriers (X:=R i)).1 a
  letI : CompactSpace K := isCompact_iff_compactSpace.mp c
  let f := (inclusion (R i)).comp (inclusion K)
  have van : hm f y = 0 := (hm_comp_apply _ _ _).trans h
  obtain ⟨A,ca,b,e⟩ := (External.compact_carriers (X:=X)).2 K f y van
  obtain ⟨l,sub⟩ := exhaust A ca
  obtain ⟨j,ij,lj⟩ := dir i l
  refine ⟨j,ij,?_⟩
  have into : A ⊆ R j := sub.trans (mono lj)
  rw [← hm_comp_apply]
  change hm ((restrictTo into).comp (submap b)) y = 0
  rw [hm_comp_apply,e,map_zero]

/-- Universal property with the indicated transition and structure maps. -/
def ColimitH₂ (mono : Monotone R) : Prop :=
  ∀ (B : Type u) [AddCommGroup B] (l : ∀ i, H₂ (R i) →ₗ[ℤ] B),
    (∀ i j (h : i ≤ j) a, l j (hm (restrictTo (mono h)) a) = l i a) →
    ∃! L : H₂ X →ₗ[ℤ] B, ∀ i a, L (hm (inclusion (R i)) a) = l i a

include dir mono exhaust in
theorem direct_limit : ColimitH₂ R mono := by
  intro B _ l compat
  have factor (i j : I) (a : H₂ (R i)) (b : H₂ (R j))
      (eq : hm (inclusion (R i)) a = hm (inclusion (R j)) b) : l i a = l j b := by
    obtain ⟨k,ik,jk⟩ := dir i j
    have vanish : hm (inclusion (R k))
        (hm (restrictTo (mono ik)) a - hm (restrictTo (mono jk)) b) = 0 := by
      rw [map_sub,transfer_inclusion,transfer_inclusion,eq,sub_self]
    obtain ⟨t,kt,h⟩ := eventually_zero R dir mono exhaust k _ vanish
    have h' := congrArg (l t) h
    rw [compat _ _ kt,map_sub,compat _ _ ik,compat _ _ jk,map_zero] at h'
    exact sub_eq_zero.mp h'
  choose i a rep using eventually_represented R exhaust
  let F (v : H₂ X) := l (i v) (a v)
  have FL (j : I) (b : H₂ (R j)) : F (hm (inclusion (R j)) b) = l j b :=
    factor _ _ _ _ (rep _)
  let M : H₂ X →ₗ[ℤ] B :=
    { toFun := F
      map_add' := by
        intro v z
        obtain ⟨k,h,g⟩ := dir (i v) (i z)
        have hz : hm (inclusion (R k)) (hm (restrictTo (mono h)) (a v) +
            hm (restrictTo (mono g)) (a z)) = v + z := by
          rw [map_add,transfer_inclusion,transfer_inclusion,rep,rep]
        rw [← hz,FL,map_add,compat _ _ h,compat _ _ g]
      map_smul' := by
        intro n v
        have e : hm (inclusion (R (i v))) (n • a v) = n • v := by rw [map_smul,rep]
        rw [← e,FL,map_smul]
        rfl }
  refine ⟨M,FL,?_⟩
  intro L hL
  ext z
  exact (congrArg L (rep z).symm).trans (hL _ _)

end Sum
end SurfaceConcordance
