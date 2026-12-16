module

public import Brunnian.Basis.Position
public import Brunnian.Essential.Outside

/-!
# Collar and ball arguments used in simultaneous surgery

The extension principle below is for arbitrary compact smooth pieces with
boundary. It is used once to attach a cap and once to fill an auxiliary
puncture. The auxiliary ball is later moved away from lower-dimensional
disks, keeping the prescribed boundary link fixed.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Basis
open Function Set

variable {H X Y K : Region} {a b f : V → V} {ι : Type}

/-- Elementary facts about the explicit disk, solid torus, and cap models. -/
structure Shapes : Prop where
  diskMan : ManifoldDim 4 (disk 4)
  diskCpt : IsCompact (disk 4)
  diskFace : bd4 (disk 4) = sphere 3
  handleMan : ManifoldDim 4 handle
  handleCpt : IsCompact handle
  handleFace : bd4 handle = seam
  capMan : ManifoldDim 4 cap
  capCpt : IsCompact cap
  capFace : bd4 cap = seam
  beltCpt : IsCompact belt
  beltInt : belt ⊆ int4 cap

/-- The standard decomposition of the round S⁴ as the boundary of the
rounded product D² × D³, including the standard equatorial sphere. -/
structure RoundModel where
  S : Four
  pts : S.pts = sphere 4
  closed : S.Closed
  sc : Subsingleton S.π
  c : V → V
  emb : IsEmb c cap (int4 S.pts)
  other : V → V
  exterior : IsDiff other handle (S.pts \ c '' int4 cap)
  equator : EqOn other c seam
  spans : ∃ r, IsEmb r (disk 3) S.pts ∧ r '' sphere 2 = c '' belt

/-- Cutting an interior compact full dimensional family out of a manifold
with boundary creates a smooth manifold and leaves the structure unchanged
off the closed images. -/
def CutInterior : Prop :=
  ∀ {H X : Region}, ManifoldDim 4 X → ManifoldDim 4 H → IsCompact H →
    ∀ {ι : Type} [Finite ι] {u : ι → V → V}, Tubes H X u →
      ManifoldDim 4 (drill H X u) ∧
        ∀ x ∈ int4 X, (∀ j, x ∉ u j '' H) → x ∈ int4 (drill H X u)

/-- Relative smooth collar uniqueness at a seam. An exterior embedding
which matches the boundary coordinates extends over the pieces, retaining
its exterior values and any compact set of interior coordinates. -/
def CollarExtension : Prop :=
  ∀ {H X Y : Region}, ManifoldDim 4 X → ManifoldDim 4 Y →
    ManifoldDim 4 H → IsCompact H →
    ∀ {a b f : V → V}, IsEmb a H (int4 X) → IsEmb b H (int4 Y) →
      IsEmb f (X \ a '' int4 H) (Y \ b '' int4 H) →
      (∀ z ∈ bd4 H, f (a z) = b z) →
      ∀ {K : Region}, IsCompact K → K ⊆ int4 H →
        ∃ g, IsEmb g X Y ∧ EqOn g f (X \ a '' int4 H) ∧ g '' (a '' H) = b '' H ∧
          ∀ z ∈ K, g (a z) = b z

/-- The complement of an embedded parametrized 4-ball in a standard
sphere, by ball isotopy. The embedding of the full ball is essential. -/
def SpherePuncture : Prop :=
  ∀ {X : Region}, Diffeomorphic X (sphere 4) →
    ∀ {a : V → V}, IsEmb a (disk 4) (int4 X) →
      ∃ g, IsDiff g (disk 4) (X \ a '' int4 (disk 4)) ∧ EqOn g a (sphere 3)

/-- A finite union of compact smooth images of 3-balls misses an open set
in dimension four (Sard's theorem). -/
def ThinDisks : Prop :=
  ∀ (X : Four), X.Closed → ∀ {ι : Type} [Finite ι] (u : ι → V → V),
    (∀ i, IsEmb (u i) (disk 3) X.pts) →
    ∃ U : Region, IsOpen U ∧ (U ∩ X.pts).Nonempty ∧ ∀ i, Disjoint U (u i '' disk 3)

/-- Ball isotopy in the connected open complement of a finite smooth
codimension-two link, extended by the identity near the link. -/
def BallMotion : Prop :=
  ∀ {X : Four}, X.Closed → ∀ {ι : Type} [Finite ι] {v : ι → V → V}, Tubes cap X.pts v →
    ∀ {a : V → V}, IsEmb a (disk 4) (int4 X.pts) →
      (∀ j, Disjoint (a '' disk 4) (v j '' belt)) →
      ∀ U : Region, IsOpen U → (U ∩ X.pts).Nonempty → (∀ j, Disjoint U (v j '' belt)) →
        ∃ g, IsDiff g X.pts X.pts ∧ (∀ j, EqOn g id (v j '' belt)) ∧ g '' (a '' disk 4) ⊆ U

/-- Common geometric inputs for cutting and attaching. -/
structure GluingInputs : Prop where
  shapes : Shapes
  round : Nonempty RoundModel
  cut : CutInterior
  attach : CollarExtension
  puncture : SpherePuncture
  thin : ThinDisks
  move : BallMotion

theorem closed_int {M : Four} (hM : M.Closed) : int4 M.pts = M.pts :=
  Body.int_eq_of_closed hM

theorem ball_edge (D : Shapes) (ha : IsEmb a (disk 4) (int4 X))
    {z : V} (hz : z ∈ sphere 3) : a z ∈ X \ a '' int4 (disk 4) := by
  have he : z ∈ bd4 (disk 4) := D.diskFace.symm ▸ hz
  refine ⟨(into_region ha).maps he.1, ?_⟩
  rintro ⟨x,hx,heq⟩
  exact he.2 (ha.inj (inside_subset hx) he.1 heq ▸ hx)

theorem image_decomp (ha : IsEmb a H (int4 X)) (f : V → V) :
    f '' X = f '' (X \ a '' int4 H) ∪ f '' (a '' H) := by
  rw [← image_union]
  apply congrArg (f '' ·)
  exact Subset.antisymm (fun x hx => by
    by_cases h : x ∈ a '' int4 H
    · exact Or.inr (image_mono inside_subset h)
    · exact Or.inl ⟨hx,h⟩) (union_subset sdiff_subset (into_region ha).maps.image_subset)

theorem fill (Hc : CollarExtension) (hX : ManifoldDim 4 X) (hY : ManifoldDim 4 Y)
    (hH : ManifoldDim 4 H) (hc : IsCompact H)
    (ha : IsEmb a H (int4 X)) (hb : IsEmb b H (int4 Y))
    (hf : IsDiff f (X \ a '' int4 H) (Y \ b '' int4 H))
    (hs : ∀ z ∈ bd4 H, f (a z) = b z) :
    ∃ g, IsDiff g X Y ∧ EqOn g f (X \ a '' int4 H) := by
  obtain ⟨g,hg,he,hi,_⟩ := Hc hX hY hH hc ha hb hf.toIsEmb hs isCompact_empty (empty_subset _)
  refine ⟨g,hg.on_image Subset.rfl ?_,he⟩
  rw [image_decomp ha g,image_congr he,hf.image,hi]
  simpa only [image_id] using (image_decomp hb id).symm

theorem span_away (H : GluingInputs) {M : Four} (hM : M.Closed)
    [Finite ι] {v : ι → V → V} (hv : Tubes cap M.pts v)
    (ha : IsEmb a (disk 4) (int4 M.pts)) (ho : ∀ j, Disjoint (a '' disk 4) (v j '' belt))
    (hs : Spanned (fun j => v j '' belt) M.pts) :
    Spanned (fun j => v j '' belt) (M.pts \ a '' disk 4) := by
  obtain ⟨d,hd,hdd,hb⟩ := hs
  change ∀ j, d j '' sphere 2 = v j '' belt at hb
  obtain ⟨U,hU,hu,hdis⟩ := H.thin M hM d hd
  obtain ⟨g,hg,hfix,hgu⟩ := H.move hM hv ha ho U hU hu (by
    intro j
    rw [← hb j]
    exact (hdis j).mono_right (image_mono (sphere_disk 2)))
  obtain ⟨f,hf,hfg,hgf⟩ := hg.inverse_exists
  refine ⟨fun j => f ∘ d j,fun j => ?_, ?_, fun j => ?_⟩
  · refine (hf.toIsEmb.comp (hd j)).restrict Subset.rfl (fun x hx => ⟨hf.maps ((hd j).maps hx),?_⟩)
    intro he
    have hu' := hgu ⟨_,he,rfl⟩
    change g (f (d j x)) ∈ U at hu'
    rw [hgf ((hd j).maps hx)] at hu'
    exact disjoint_left.mp (hdis j) hu' ⟨x,hx,rfl⟩
  · intro j k hjk
    refine disjoint_left.mpr ?_
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    exact disjoint_left.mp (hdd hjk) ⟨x,hx,rfl⟩
      ⟨y,hy,hf.inj ((hd k).maps hy) ((hd j).maps hx) e⟩
  · rw [image_comp,hb j]
    apply (image_congr (show EqOn f id (v j '' belt) from ?_)).trans (image_id _)
    intro x hx
    have hm : x ∈ M.pts := by
      rw [← hb j] at hx
      exact (hd j).maps.image_subset (image_mono (sphere_disk 2) hx)
    exact (congrArg f (hfix j hx).symm).trans (hfg hm)

end Brunnian.Basis
