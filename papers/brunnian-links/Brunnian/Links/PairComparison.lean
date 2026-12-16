module

public import Brunnian.Association.Applications
public import Brunnian.Satellite.Sublinks
public import Brunnian.Links.Unlabeled
public import Brunnian.Surgery.Relabel

/-!
# Unmarked pair equivalence, arbitrary gluing maps and sphere summands

Direct forms of three unnumbered assertions in Section 3.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set KnotUnits

variable {ι κ : Type} {C : LinkData κ} {D : LinkData ι}

def LinkData.relabel (C : LinkData κ) (e : ι ≃ κ) : LinkData ι where
  u := C.u ∘ e
  v := C.v ∘ e
  X := C.X
  O := C.O
  Y := C.Y
  p := C.p
  Xpts := C.Xpts.trans (drill_equiv e _ _ _).symm
  Opts := C.Opts.trans (congrArg (fun Z => sphere 4 \ Z)
    (e.surjective.iUnion_comp (fun i => C.u i '' belt)).symm)
  surgery := C.surgery.relabel e
  compact := C.compact
  closed := C.closed
  boundary := C.boundary.trans (e.surjective.iUnion_comp (fun i => C.u i '' seam)).symm

theorem SphereSystem.image {X Y : Region} {L : ι → Region} {f : V → V}
    (h : SphereSystem L X) (d : IsEmb f X Y) :
    SphereSystem (fun i => f '' L i) Y := by
  refine ⟨fun i => (image_mono (h.sub i)).trans d.maps.image_subset,
    fun i => (h.spheres i).trans ⟨f,d.on_image (h.sub i) rfl⟩,?_⟩
  intro i j ne
  apply disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
  exact disjoint_left.mp (h.disjoint ne) hx
    (d.inj (h.sub j hy) (h.sub i hx) eq ▸ hy)

variable [Finite ι] [Finite κ]

theorem PairDiff.three_manifolds (h : PairDiff (sphere 4) D.L C.L)
    (P : RecognitionInputs) :
    Diffeomorphic D.X.pts C.X.pts ∧ Diffeomorphic D.O.pts C.O.pts ∧
    Diffeomorphic D.Y.pts C.Y.pts := by
  obtain ⟨f,hf,he⟩ := h
  rw [image_iUnion] at he
  obtain ⟨e,he'⟩ := ((D.system P.basis.belt_model).image hf.toIsEmb).labels
    (C.system P.basis.belt_model) he
  obtain ⟨p⟩ := compare_peripherals (D := D) (C := C.relabel e) P hf he'
  exact ⟨p.exterior.diffeomorphic,p.complement.diffeomorphic,p.surgery.diffeomorphic⟩

/-- In a second filling Y, the map p identifies the drilled manifold with
the compact exterior. The maps r i can be arbitrary seam diffeomorphisms. -/
theorem LinkData.arbitrary_gluing (D : LinkData ι) (P : RecognitionInputs)
    {Y : Four} (cy : Y.Closed) {v r : ι → V → V} (t : Tubes handle Y.pts v)
    {p : V → V} (hp : IsDiff p (drill handle Y.pts v) D.X.pts)
    (hr : ∀ i, IsDiff (r i) seam seam)
    (he : ∀ i, EqOn (p ∘ v i) (D.u i ∘ r i) seam) :
    Diffeomorphic Y.pts D.Y.pts := by
  obtain ⟨j,_,hj,hd,_⟩ := D.in_surgery P.basis.surgery P.std
  choose g hg eg using fun i => P.extendHandle (r i) (hr i)
  have face (i : ι) : EqOn ((j.f ∘ p) ∘ v i) (D.v i ∘ g i) (bd4 handle) := by
    intro z hz
    have a := P.std.boundary.le hz
    exact (congrArg j.f (he i a)).trans
      ((hj i ((hr i).maps a)).trans (congrArg (D.v i) (eg i a).symm))
  obtain ⟨q,hq,_⟩ := t.smooth_extend D.surgery.old P.paste cy D.closed P.std.compact
    P.basis.gluing.shapes.handleMan hg (hd.comp hp) face
  exact ⟨q,hq⟩

theorem Excluded.no_literal_sphere_sum (h : Excluded D) (R : RecognitionInputs)
    (r : SmoothReplacement) (hb : D.HasBasis) {N J : Four} {s : ℕ}
    (hn : HomotopyFourSphere N) (hj : IsJ s J) :
    ¬ IsSum J.pts N.pts D.Y.pts := by
  let G := R.basis.gluing
  exact fun d => h.no_sphere_summand R hb hn s
    (WithHandles.of_sum r G.move G.attach G.puncture hn.1 D.closed hj d)

end Brunnian
