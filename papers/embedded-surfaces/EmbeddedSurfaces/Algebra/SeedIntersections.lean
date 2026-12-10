import EmbeddedSurfaces.Algebra.OddDouble
import EmbeddedSurfaces.Algebra.BoundaryPair

/-! Peripheral intersections in the algebraic models of the seed exteriors.
All groups below are actual amalgams, free groups or their direct products. -/
namespace EmbeddedSurfaces.SeedIntersections
open Amalgam DoubleEmbedding OddDouble
variable {U : Type*} [Group U] (C W : Subgroup U)

private abbrev Z := Multiplicative ℤ
private abbrev oneTurn : Z := Multiplicative.ofAdd 1

private def firstCount : Extension C →* Z := extend C 1 oneTurn fun _ => Commute.all _ _

/-- Count both longitude letters with weight one and the original group with weight zero. -/
def totalExponent : Ambient C W →* Z :=
  extend _ (firstCount C) oneTurn fun _ => Commute.all _ _

private theorem vertex_zero (u : U) : totalExponent C W (firstVertex C W u) = 1 := by
  rw [firstVertex,MonoidHom.comp_apply,totalExponent,extend_incl,firstCount,extend_incl]; rfl

theorem seed_in_kernel : (OddDouble.embed C W).range ≤ (totalExponent C W).ker := by
  rw [range_embed]
  apply sup_le (sup_le ?_ ?_)
  · apply Subgroup.zpowers_le.mpr
    change totalExponent C W (stable _ * (incl _ (stable C))⁻¹) = 1
    rw [map_mul,map_inv,totalExponent,extend_stable,extend_incl,firstCount,extend_stable,mul_inv_cancel]
  · rintro _ ⟨u,rfl⟩
    exact vertex_zero C W u
  · rintro _ ⟨u,rfl⟩
    change totalExponent C W (incl (W.map (incl C)) (stable C) * firstVertex C W u *
      (incl (W.map (incl C)) (stable C))⁻¹) = 1
    rw [map_mul,map_mul,map_inv,vertex_zero,mul_one,mul_inv_cancel]

/-- Peripheral subgroup from the first centralizer extension, in the final ambient group. -/
def firstLattice : C × Z →* Ambient C W :=
  (incl (W.map (incl C))).comp (right C.subtype (MonoidHom.inl C Z))

/-- Peripheral subgroup from the second centralizer extension. -/
def secondLattice : W × Z →* Ambient C W :=
  (right (W.map (incl C)).subtype (MonoidHom.inl _ Z)).comp
    (((incl C).subgroupMap W).prodMap (MonoidHom.id Z))

private theorem split_lattice {A B : Type*} [Group A] [Group B] (S : Subgroup A)
    (χ : A →* Z) (ker : S ≤ χ.ker) (f : B × Z →* A) (i : B →* A)
    (hi : i.range ≤ S) (base : ∀ b, f (b,1) = i b) (count : ∀ b n, χ (f (b,n)) = n) :
    S ⊓ f.range = i.range := by
  apply le_antisymm
  · rintro _ ⟨hs,⟨⟨b,n⟩,rfl⟩⟩
    have hz : χ (f (b,n)) = 1 := ker hs
    rw [count] at hz
    subst n
    exact ⟨b,(base b).symm⟩
  · apply le_inf hi
    rintro _ ⟨b,rfl⟩
    exact ⟨(b,1),base b⟩

/-- The odd seed meets the first boundary–longitude lattice in the first boundary subgroup. -/
theorem first_boundary_intersection :
    (OddDouble.embed C W).range ⊓ (firstLattice C W).range = C.map (firstVertex C W) := by
  rw [show C.map (firstVertex C W) = ((firstVertex C W).comp C.subtype).range by
    rw [MonoidHom.range_comp,Subgroup.range_subtype]]
  apply split_lattice _ _ (seed_in_kernel C W) (firstLattice C W)
  · rintro _ ⟨b,rfl⟩
    exact ⟨HNNExtension.of (left C.subtype C.subtype (b : U)),embed_firstVertex C W b⟩
  · intro b
    exact congrArg (incl (W.map (incl C))) (edge_identification C.subtype (MonoidHom.inl C Z) b).symm
  · intro b n
    change totalExponent C W (incl _ _) = _
    rw [totalExponent,extend_incl,firstCount,extend_product]
    change 1 * (Multiplicative.ofAdd (1 : ℤ) : Z) ^ n.toAdd = n
    rw [one_mul]
    exact (MonoidHom.apply_mint Z (MonoidHom.id Z) n).symm

/-- The odd seed meets the second boundary–longitude lattice in the second boundary subgroup. -/
theorem second_boundary_intersection :
    (OddDouble.embed C W).range ⊓ (secondLattice C W).range = W.map (firstVertex C W) := by
  rw [show W.map (firstVertex C W) = ((firstVertex C W).comp W.subtype).range by
    rw [MonoidHom.range_comp,Subgroup.range_subtype]]
  apply split_lattice _ _ (seed_in_kernel C W) (secondLattice C W)
  · rintro _ ⟨b,rfl⟩
    exact ⟨HNNExtension.of (left C.subtype C.subtype (b : U)),embed_firstVertex C W b⟩
  · intro b
    exact (edge_identification (W.map (incl C)).subtype (MonoidHom.inl _ Z) ((incl C).subgroupMap W b)).symm
  · intro b n
    change totalExponent C W (right _ _ (((incl C).subgroupMap W b),n)) = _
    rw [totalExponent,extend_product]
    change firstCount C (incl C b) * _ = _
    rw [firstCount,extend_incl]
    change 1 * (Multiplicative.ofAdd (1 : ℤ) : Z) ^ n.toAdd = n
    rw [one_mul]
    exact (MonoidHom.apply_mint Z (MonoidHom.id Z) n).symm

/-- The edge subgroup of the marked meridian-centralizer product determined by A. -/
abbrev edgeLattice {F : Type*} [Group F] (A : Subgroup F) := A.prod (⊤ : Subgroup Z)

/-- A rebased peripheral lattice has exactly its rebased free factor and the unchanged meridian. -/
theorem conjugate_lattice {F : Type*} [Group F] (A : Subgroup F) (x : F) :
    (edgeLattice A).map (MulAut.conj (x, (1 : Z))).toMonoidHom =
      edgeLattice (A.map (MulAut.conj x).toMonoidHom) := by
  ext ⟨y,z⟩
  rw [Subgroup.mem_map_equiv]
  change x⁻¹*y*x ∈ A ∧ (1:Z)⁻¹*z*1 ∈ (⊤ : Subgroup Z) ↔
    y ∈ A.map (MulAut.conj x).toMonoidHom ∧ z ∈ (⊤ : Subgroup Z)
  rw [Subgroup.mem_map_equiv]
  simp [MulAut.conj_symm_apply]

private theorem edge_intersection {F : Type*} [Group F] {A B : Subgroup F} (h : A ⊓ B = ⊥) :
    edgeLattice A ⊓ edgeLattice B = edgeLattice (⊥ : Subgroup F) := by
  ext ⟨g,z⟩
  change (g ∈ A ∧ z ∈ (⊤ : Subgroup Z)) ∧ (g ∈ B ∧ z ∈ (⊤ : Subgroup Z)) ↔
    g ∈ (⊥ : Subgroup F) ∧ z ∈ (⊤ : Subgroup Z)
  simpa only [Subgroup.mem_top,true_and,and_true,Subgroup.mem_inf] using
    (show g ∈ A ⊓ B ↔ g ∈ (⊥ : Subgroup F) by rw [h])

/-- In the even seed, the adjacent base-vertex edge stabilizers meet in the
meridian factor when the intervening old syllable lies outside the boundary group. -/
theorem even_axis_intersection {α : Type*} (w x : FreeGroup α)
    (root : FreeBoundary.RootFree w) (hx : x ∉ Subgroup.zpowers w) :
    edgeLattice (Subgroup.zpowers w) ⊓
      (edgeLattice (Subgroup.zpowers w)).map (MulAut.conj (x,(1:Z))).toMonoidHom =
        edgeLattice (⊥ : Subgroup (FreeGroup α)) := by
  rw [conjugate_lattice]
  apply edge_intersection
  apply eq_bot_iff.mpr
  intro y hy
  change y = 1
  by_contra hne
  exact hx (FreeBoundary.malnormal_zpowers root x y hy.1 hne hy.2)

/-- In the odd seed, any rebasing of the second boundary leaves the two
boundary edge stabilizers with precisely the common meridian factor. -/
theorem odd_axis_intersection {r : ℕ} (hr : r ≠ 0) (x : FreeBoundary.SurfaceFree r) :
    (edgeLattice (Subgroup.zpowers (FreeBoundary.secondBoundary r))).map
      (MulAut.conj (x,(1:Z))).toMonoidHom ⊓ edgeLattice (Subgroup.zpowers (FreeBoundary.firstBoundary r)) =
        edgeLattice (⊥ : Subgroup (FreeBoundary.SurfaceFree r)) := by
  rw [conjugate_lattice]
  exact edge_intersection (FreeBoundary.boundary_cyclic_disjoint hr x)

#print axioms even_axis_intersection
#print axioms odd_axis_intersection
#print axioms first_boundary_intersection
#print axioms second_boundary_intersection

end EmbeddedSurfaces.SeedIntersections
