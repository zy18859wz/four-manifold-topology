module

public import Brunnian.Links.Recognition

/-!
# Independence of the neighborhoods and the edge coordinates

A peripheral comparison preserves the signed homology classes of all
meridians. It does not require that the restriction to the face be a
product of two maps, or even preserve its orientation. The filling over
the surgery handles uses the full boundary extension theorem.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set KnotUnits

variable {ι : Type} {D C : LinkData ι} {X Y : Four} {u v : ι → V → V}

/-- A diffeomorphism with a possibly different reparametrization at each face. -/
structure Peripheral (X Y : Four) (u v : ι → V → V) where
  j : Emb X Y
  diff : IsDiff j.f X.pts Y.pts
  faces : ∀ i, ∃ r, IsDiff r seam seam ∧ EqOn (j.f ∘ u i) (v i ∘ r) seam

namespace Peripheral

variable (a : Peripheral X Y u v)

theorem iso : Bijective a.j.π := a.j.bijective a.diff

theorem diffeomorphic (a : Peripheral X Y u v) : Diffeomorphic X.pts Y.pts := ⟨_,a.diff⟩

theorem meridian {i : ι} {x : X.π} (h : Meridian X (u i) x) :
    Meridian Y (v i) (a.j.π x) := by
  obtain ⟨r,hr,he⟩ := a.faces i
  obtain ⟨s,hs,_,hrs⟩ := hr.inverse_exists
  exact (((h.map a.j).congr he).reparam hs).congr (fun z hz => congrArg (v i) (hrs hz))

theorem basis {b : FreeGroup ι ≃* X.π} (hb : MeridianBasis X u b) :
    MeridianBasis Y v (b.trans (a.j.equiv a.iso)) := fun i => a.meridian (hb i)

end Peripheral

/-- Compact exterior, literal complement, and ordinary surgery data. -/
structure PeripheralComparisons (D C : LinkData ι) where
  exterior : Peripheral D.X C.X D.u C.u
  complement : Peripheral D.O C.O D.u C.u
  surgery : Peripheral D.Y C.Y D.v C.v

variable [Finite ι] {f : V → V}

theorem OnFaces.surgery_peripheral (h : OnFaces D C f) (R : RecognitionInputs)
    (hf : IsDiff f D.X.pts C.X.pts) : Nonempty (Peripheral D.Y C.Y D.v C.v) := by
  obtain ⟨j,r,hj,hr,e⟩ := h.outside R.basis.surgery R.std R.extendHandle
  obtain ⟨H,hH⟩ := R.std.model
  have hm : ManifoldDim 4 handle := hH ▸ H.manifold
  obtain ⟨g,hg,he⟩ := D.surgery.old.smooth_extend C.surgery.old R.paste D.closed C.closed
    R.std.compact hm hr (hj.comp (hf.comp D.outside)) e
  refine ⟨Emb.ofMap D.Y C.Y hg.toIsEmb,hg,fun i => ⟨r i,?_,(he i).mono seam_subset_handle⟩⟩
  rw [← R.std.boundary]
  exact (hr i).on_edge 4

theorem compare_peripherals (R : RecognitionInputs) (hf : IsDiff f (sphere 4) (sphere 4))
    (he : ∀ i, f '' D.L i = C.L i) : Nonempty (PeripheralComparisons D C) := by
  obtain ⟨g,hg,hx,face,_,e⟩ := compare_tubes R.link R.uniq R.shapes hf he
  have ho : IsDiff g D.O.pts C.O.pts := by
    rw [D.open_eq,C.open_eq]
    exact hg.sdiff D.union_sub ((image_iUnion ..).trans (iUnion_congr e))
  obtain ⟨a⟩ := face.surgery_peripheral R hx
  exact ⟨⟨Emb.ofMap D.X C.X hx.toIsEmb,hx,face⟩,⟨Emb.ofMap D.O C.O ho.toIsEmb,ho,face⟩,a⟩

theorem LinkData.change_coordinates (R : RecognitionInputs) (he : D.L = C.L) :
    Nonempty (PeripheralComparisons D C) :=
  compare_peripherals R (.id _) (fun i => (image_id _).trans (congrFun he i))

end Brunnian
