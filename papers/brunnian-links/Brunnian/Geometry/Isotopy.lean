module

public import Brunnian.Geometry.Ambient
public import Brunnian.Geometry.Surgery

/-!
# Isotopies, sphere links and unmarked pairs

Positive results keep the component labels. Negative results exclude even
a map carrying the union to the union, with no orientation condition.
The word "unlink" has the geometric meaning of bounding disjoint balls.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function

variable {ι κ : Type} {s : Bool} {X Y R : Region} {L K N : ι → Region}

/-- Ambient isotopy, topological for false and smooth for true. -/
def Isotopic (s : Bool) (X R : Region) (L K : ι → Region) : Prop :=
  ∃ H : Motion s X R, ∀ i, H.last '' L i = K i

def PairDiff (X : Region) (L : ι → Region) (K : κ → Region) : Prop :=
  ∃ f, IsDiff f X X ∧ f '' (⋃ i, L i) = ⋃ j, K j

theorem PairDiff.complement {K : κ → Region} (h : PairDiff X L K)
    (hL : ∀ i, L i ⊆ X) :
    Diffeomorphic (X \ ⋃ i, L i) (X \ ⋃ j, K j) := by
  obtain ⟨f,hf,he⟩ := h
  exact ⟨f,hf.sdiff (iUnion_subset hL) he⟩

theorem LeftInvOn.undo_image {f g : V → V} {U W : Region}
    (hl : Set.LeftInvOn g f X) (h : U ⊆ X) (he : f '' U = W) : g '' W = U := by
  subst W
  rw [image_image]
  exact (image_congr (show EqOn (g ∘ f) id U from fun _ hx => hl (h hx))).trans (image_id U)

namespace Isotopic

theorem refl (s : Bool) (X R : Region) (L : ι → Region) : Isotopic s X R L L :=
  ⟨Motion.refl s X R,fun i => image_id (L i)⟩

theorem trans (h : Isotopic s X R L K) (k : Isotopic s X R K N) (hL : ∀ i, L i ⊆ X) :
    Isotopic s X R L N := by
  obtain ⟨H,hH⟩ := h
  obtain ⟨G,hG⟩ := k
  refine ⟨G.comp H,fun i => ?_⟩
  rw [image_congr ((G.comp_last H).mono (hL i)),image_comp,hH,hG]

theorem symm (h : Isotopic s X R L K) (hr : R ⊆ X) (hL : ∀ i, L i ⊆ X) :
    Isotopic s X R K L := by
  obtain ⟨H,hH⟩ := h
  exact ⟨H.symm hr,fun i => LeftInvOn.undo_image (H.left_last hr) (hL i) (hH i)⟩

theorem reindex (h : Isotopic s X R L K) (a : κ → ι) : Isotopic s X R (L ∘ a) (K ∘ a) := by
  obtain ⟨H,hH⟩ := h
  exact ⟨H,fun i => hH (a i)⟩

theorem forget (h : Isotopic s X R L K) : Isotopic false X R L K := by
  obtain ⟨H,hH⟩ := h
  exact ⟨H.forget,hH⟩

theorem pair (h : Isotopic true X R L K) (hr : R ⊆ X) : PairDiff X L K := by
  obtain ⟨H,hH⟩ := h
  exact ⟨H.last,H.diff hr,by rw [image_iUnion]; exact iUnion_congr hH⟩

end Isotopic

/-- A sphere system, without framings or basings. -/
structure SphereSystem (L : ι → Region) (X : Region) : Prop where
  sub : ∀ i, L i ⊆ X
  spheres : ∀ i, Diffeomorphic (sphere 2) (L i)
  disjoint : Pairwise (fun i j => Disjoint (L i) (L j))

theorem sphere_disk_subset (n : ℕ) : sphere n ⊆ disk (n+1) := fun _ hx => ⟨hx.1,hx.2.le⟩

namespace Spanned

theorem system (h : Spanned L X) : SphereSystem L X := by
  obtain ⟨b,hb,hd,hL⟩ := h
  refine ⟨fun i => ?_,fun i => ⟨b i,(hb i).on_image (sphere_disk_subset 2) (hL i)⟩,?_⟩
  · rw [← hL]
    exact (image_mono (sphere_disk_subset 2)).trans (hb i).maps.image_subset
  · intro i j hij
    rw [← hL,← hL]
    exact (hd hij).mono (image_mono (sphere_disk_subset 2)) (image_mono (sphere_disk_subset 2))

theorem map {f : V → V} (h : Spanned L X) (e : IsEmb f X Y)
    (he : ∀ i, f '' L i = K i) : Spanned K Y := by
  obtain ⟨b,hb,hd,hL⟩ := h
  refine ⟨fun i => f ∘ b i,fun i => e.comp (hb i),?_,fun i => ?_⟩
  · intro i j hij
    rw [image_comp,image_comp]
    rw [disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,heq⟩
    have eq := e.inj ((hb j).maps.image_subset hy) ((hb i).maps.image_subset hx) heq
    exact disjoint_left.mp (hd hij) hx (eq ▸ hy)
  · rw [image_comp,hL,he]

theorem subfamily (h : Spanned L X) (S : Set ι) : Spanned (fun i : S => L i) X := by
  obtain ⟨b,hb,hd,hL⟩ := h
  exact ⟨fun i => b i,fun i => hb i,fun _ _ hne => hd (Subtype.val_injective.ne hne),fun i => hL i⟩

theorem via_isotopy (h : Spanned L X) (a : Isotopic true X ∅ L K) : Spanned K X := by
  obtain ⟨H,hH⟩ := a
  exact h.map (H.diff (empty_subset _)).toIsEmb hH

end Spanned

/-- Disk embedding theorem with isotopy extension, for a finite family of
disjoint **unoriented** smooth 3-disks in the standard four-sphere. -/
def DiskIsotopy : Prop :=
  ∀ {ι : Type} [Finite ι] {b c : ι → V → V},
    (∀ i, IsEmb (b i) (disk 3) (sphere 4)) →
    (∀ i, IsEmb (c i) (disk 3) (sphere 4)) →
    Pairwise (fun i j => Disjoint (b i '' disk 3) (b j '' disk 3)) →
    Pairwise (fun i j => Disjoint (c i '' disk 3) (c j '' disk 3)) →
    Isotopic true (sphere 4) ∅ (fun i => b i '' disk 3) (fun i => c i '' disk 3)

theorem Spanned.isotopic [Finite ι] (h : Spanned L (sphere 4)) (k : Spanned K (sphere 4))
    (move : DiskIsotopy) (face : edge 3 (disk 3) = sphere 2) :
    Isotopic true (sphere 4) ∅ L K := by
  obtain ⟨b,hb,db,hbL⟩ := h
  obtain ⟨c,hc,dc,hcK⟩ := k
  obtain ⟨H,hH⟩ := move hb hc db dc
  refine ⟨H,fun i => ?_⟩
  have e := ((H.diff (empty_subset _)).toIsEmb.on_image (hb i).maps.image_subset
    (hH i)).image_edge 3
  have fb := (hb i).onto_image.image_edge 3
  have fc := (hc i).onto_image.image_edge 3
  rw [face,hbL] at fb
  rw [face,hcK] at fc
  change H.last '' edge 3 (b i '' disk 3) = edge 3 (c i '' disk 3) at e
  rwa [← fb,← fc] at e

/-- The three conclusions of the definition in the introduction, with
an arbitrary specified unlink as reference. -/
structure ExoticBrunnian (L U : ι → Region) : Prop where
  components : 2 ≤ Nat.card ι
  link : SphereSystem L (sphere 4)
  unlink : Spanned U (sphere 4)
  topological : Isotopic false (sphere 4) ∅ L U
  proper : ∀ S : Set ι, S ≠ univ →
    Isotopic true (sphere 4) ∅ (fun i : S => L i) (fun i : S => U i)
  exotic : ¬ PairDiff (sphere 4) L U

end Brunnian
