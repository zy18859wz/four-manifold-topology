module

public import Brunnian.Links.Unlabeled
public import Brunnian.Partner.LinkCut

/-! # Boundary components, including the empty link -/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function KnotUnits

/-- Components as actual subsets of the ambient Euclidean space. -/
def ComponentsOf (X : Region) := {s : Region // ∃ x ∈ X, connectedComponentIn X x = s}

variable {ι : Type} [Finite ι] {A : ι → Region} {X : Region}

theorem Pieces.component (p : Pieces A) (c : ∀ i, IsConnected (A i))
    (e : X = ⋃ i, A i) {x : V} {i : ι} (hx : x ∈ A i) :
    connectedComponentIn X x = A i := by
  have s := (subset_iUnion A i).trans e.ge
  have a := (c i).2.subset_connectedComponentIn hx s
  exact Subset.antisymm (p.contained isPreconnected_connectedComponentIn
    ((connectedComponentIn_subset _ _).trans e.le) ⟨x,a hx,hx⟩) a

theorem Pieces.components (p : Pieces A) (c : ∀ i, IsConnected (A i))
    (e : X = ⋃ i, A i) :
    ∃ f : ι ≃ ComponentsOf X, ∀ i, (f i).val = A i := by
  have h (i : ι) : ∃ x ∈ X, connectedComponentIn X x = A i := by
    obtain ⟨x,hx⟩ := (c i).nonempty
    exact ⟨x,e.ge (mem_iUnion.mpr ⟨i,hx⟩),p.component c e hx⟩
  let f (i : ι) : ComponentsOf X := ⟨A i,h i⟩
  have b : Bijective f := by
    constructor
    · intro i j he
      obtain ⟨x,hx⟩ := (c i).nonempty
      have g : A i = A j := congrArg Subtype.val he
      exact p.index hx (g.le hx)
    · rintro ⟨_,x,hx,rfl⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp (e.le hx)
      exact ⟨i,Subtype.ext (p.component c e hi).symm⟩
  exact ⟨Equiv.ofBijective f b,fun _ => rfl⟩

theorem LinkData.boundary_components (D : LinkData ι) :
    ∃ f : ι ≃ ComponentsOf (bd4 D.X.pts), ∀ i, (f i).val = D.u i '' seam := by
  have e : seam = cap ∩ {x | Round.u x = 1} := by
    ext x
    exact ⟨fun a => ⟨seam_subset_cap a,a.2.1⟩,fun a => ⟨a.1.1,a.2,a.1.2.2⟩⟩
  have h : IsCompact seam := by
    rw [e]
    exact compact_cap.inter_right (isClosed_eq Round.smooth_u.continuous continuous_const)
  have p : Pieces (fun i => D.u i '' seam) :=
    ⟨fun i => h.image_of_continuousOn (D.peripheral i).smooth.continuousOn,
     fun _ _ a => (D.tubes.disjoint a).mono (image_mono seam_subset_cap)
       (image_mono seam_subset_cap)⟩
  exact p.components (fun i => connected_seam.image _ (D.peripheral i).smooth.continuousOn)
    D.boundary

end Brunnian
