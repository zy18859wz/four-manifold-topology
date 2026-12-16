module

public import Brunnian.AtlasSpectrum.Family
public import Brunnian.AtlasSpectrum.Along

/-!
# A link and its three manifolds in smooth atlases

The exterior, complement and surgery can have different underlying
topological spaces. The two inclusions specify the exterior and the
complement as subsets of the ambient manifold. The reverse surgery
diagram keeps all product framings.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Classifying.Atlas
open Set Function

variable {E F G N : Type} [TopologicalSpace E] [TopologicalSpace F]
    [TopologicalSpace G] [TopologicalSpace N] {ι : Type} {m : ℕ}

structure Link (A : Atlas 4 E) (X : Atlas 4 F) (O : Atlas 4 G) (Y : Atlas 4 N)
    (ι : Type) where
  u : ι → V → E
  v : ι → V → N
  r : N → E
  x : C(F,E)
  o : C(G,E)
  exterior : X.Diffeomorphism A x univ (drilled cap u)
  complement : O.Diffeomorphism A o univ (⋃ i, u i '' belt)ᶜ
  surgery : Y.CircleSurgery A v u r
  boundary : x '' X.boundary = ⋃ i, u i '' seam
  compact : CompactSpace F
  closed : CompactSpace N ∧ Y.boundary = ∅
  hausdorff : T2Space N
  xConn : ConnectedSpace F
  oConn : ConnectedSpace G
  yConn : ConnectedSpace N

variable {A : Atlas 4 E} {X : Atlas 4 F} {O : Atlas 4 G} {Y : Atlas 4 N}

namespace Link
variable (L : A.Link X O Y ι)

def component (i : ι) : Set E := L.u i '' belt

/-- A labelled identification of the link itself with one in the
standard four-sphere. No tube or filling compatibility is required. -/
def Labelled (D : LinkData ι) : Prop :=
  ∃ (S : Four) (f : E → S.pts), S.pts = sphere 4 ∧ A.Diffeomorphism (native S) f univ univ ∧
    ∀ i, (Subtype.val ∘ f) '' L.component i = D.L i

def xface (i : ι) : V → F := L.exterior.inverse_exists.choose ∘ L.u i

def oface (i : ι) : V → G := L.complement.inverse_exists.choose ∘ L.u i

theorem on_exterior (i : ι) (z : V) (hz : z ∈ seam) : L.u i z ∈ drilled cap L.u := by
  obtain ⟨w,_,hw⟩ := L.boundary.ge (mem_iUnion.mpr ⟨i,z,hz,rfl⟩)
  exact hw ▸ L.exterior.maps (mem_univ w)

theorem xface_apply (i : ι) (z : V) (hz : z ∈ seam) : L.x (L.xface i z) = L.u i z :=
  L.exterior.inverse_exists.choose_spec.2.2 (L.on_exterior i z hz)

theorem oface_apply (i : ι) (z : V) (hz : z ∈ seam) : L.o (L.oface i z) = L.u i z := by
  apply L.complement.inverse_exists.choose_spec.2.2
  exact fun h => L.on_exterior i z hz
    ((iUnion_mono fun _ => image_mono (KnotUnits.Round.belt_inside standard_shapes.capFace)) h)

theorem sphere (D : LinkData ι) (h : L.Labelled D) :
    ∃ P : Realization A, P.body.pts = Brunnian.sphere 4 ∧
      ∀ i, P.point '' L.component i = D.L i := by
  obtain ⟨S,f,hs,hf,he⟩ := h
  obtain ⟨g,hg,hl,_⟩ := hf.inverse_exists
  let P := Realization.parametrized S hg
  have eq : P.point = Subtype.val ∘ f := by
    funext z
    exact congrArg Subtype.val (P.identify.symm_apply_eq.mpr (hl (mem_univ z)).symm)
  exact ⟨P,hs,fun i => by rw [eq,he]⟩

end Link

structure LinkFormula (L : A.Link X O Y (Fin m)) (p : Fin m → ℕ) : Prop where
  exterior : X.Formula L.xface p
  complement : O.Formula L.oface p
  surgery : Y.Formula L.v p
  interior : X.InteriorFormula L.xface p

end Brunnian.Classifying.Atlas
