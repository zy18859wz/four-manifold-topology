module

public import Brunnian.Geometry.ExtendMotion
public import Brunnian.Satellite.TopMap
public import Brunnian.Satellite.Orientation
public import Brunnian.Satellite.Group

/-!
# Proposition 3.2

The orientation-preserving case gives an isotopy with prescribed terminal
homeomorphism. For unlinking alone the conclusion also holds without a
choice of sign, since the reference system has disjoint spanning disks.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set KnotUnits Subgroup

variable {ι : Type} {X Y : Region} {g a : V → V}

theorem Homeomorphic.symm (h : Homeomorphic X Y) : Homeomorphic Y X :=
  ⟨h.some.symm⟩

theorem Homeomorphic.trans {Z : Region} (h : Homeomorphic X Y) (e : Homeomorphic Y Z) :
    Homeomorphic X Z := ⟨h.some.trans e.some⟩

/-- Correct the smooth germ by the inverse ambient isotopy. -/
theorem TopIso.isotopy_of_germ (h : TopIso g (sphere 4) (sphere 4))
    (r : RoundInputs) (s : SphereDisks) (p : PositiveGerm g (sphere 4)) :
    ∃ H : Motion false (sphere 4) ∅, EqOn H.last g (sphere 4) := by
  obtain ⟨b,J,hb,e⟩ := p
  let I := J.symm (empty_subset _)
  have he : EqOn (I.last ∘ g) id (b '' disk 4) := by
    rintro _ ⟨z,hz,rfl⟩
    exact (congrArg I.last (e hz).symm).trans (J.left_last (empty_subset _) (hb.maps hz))
  obtain ⟨K,hK⟩ := sphere_trick r s hb ((I.top (empty_subset _)).comp h) he
  refine ⟨J.forget.comp K,fun x hx => ?_⟩
  exact ((J.forget.comp_last K) hx).trans
    ((congrArg J.last (hK hx)).trans (I.left_last (empty_subset _) (h.maps hx)))

/-- A smooth patch suffices for the unorientated unlink assertion.
The ambient disk correction is allowed either sign. -/
theorem TopIso.unlink [Finite ι] (h : TopIso g (sphere 4) (sphere 4))
    (r : RoundInputs) (s : SphereDisks) (move : DiskIsotopy)
    (ha : IsEmb a (disk 4) (sphere 4)) (hc : IsEmb (g ∘ a) (disk 4) (sphere 4))
    {U L : ι → Region} (hu : Spanned U (sphere 4)) (he : ∀ i, g '' U i = L i) :
    Isotopic false (sphere 4) ∅ L U := by
  obtain ⟨q,hq,hl,_⟩ := h.inverse_exists
  obtain ⟨d,hd,hb⟩ := s.matchDisk ha hc
  have heq : EqOn (d ∘ q) id ((g ∘ a) '' disk 4) := by
    rintro _ ⟨z,hz,rfl⟩
    exact (congrArg d (hl (ha.maps hz))).trans (hb hz)
  obtain ⟨H,hH⟩ := sphere_trick r s hc (hd.top.comp hq) heq
  let V := fun i => d '' U i
  have hV : Spanned V (sphere 4) := hu.map hd.toIsEmb (fun _ => rfl)
  have sub (i : ι) : L i ⊆ sphere 4 := (he i).ge.trans
    ((image_mono (hu.system.sub i)).trans h.maps.image_subset)
  have e : Isotopic false (sphere 4) ∅ L V := by
    refine ⟨H,fun i => ?_⟩
    rw [image_congr (hH.mono (sub i)),image_comp,
      LeftInvOn.undo_image hl (hu.system.sub i) (he i)]
  exact e.trans (hV.isotopic hu move r.threeFace).forget sub

structure SatelliteInputs : Prop where
  axis : AxisInputs
  surgery : SurgeryInputs
  cut : ExcisionInputs
  top : TopologicalInputs
  round : RoundInputs
  disks : SphereDisks
  unlink : DiskIsotopy
  extension : HandleExtension

variable {M : Four} {K : Tubed M} {w : FreeGroup ι} {U D : LinkData ι}

namespace Satellite

variable (S : Satellite K w U D)

theorem Matches.isotopy {S : Satellite K w U D} (h : Matches S g)
    (P : SatelliteInputs) (pos : S.Positive) :
    ∃ H : Motion false (sphere 4) ∅, EqOn H.last g (sphere 4) := by
  obtain ⟨a,J,ha,e⟩ := pos
  exact h.top.isotopy_of_germ P.round P.disks
    ⟨a,J,Partner.emb_target ha sdiff_subset,
      fun _ hx => (e hx).trans (h.outside (ha.maps hx)).symm⟩

theorem Matches.unlink [Finite ι] {S : Satellite K w U D} (h : Matches S g)
    (P : SatelliteInputs) : Isotopic false (sphere 4) ∅ D.L U.L := by
  obtain ⟨b,hb⟩ := (axis_exterior P.axis S.solid).symm
  let a := b ∘ NormalChart.small
  have ha := hb.toIsEmb.comp NormalChart.small_emb
  have hc : IsEmb (g ∘ a) (disk 4) (sphere 4) :=
    (S.to_sphere.comp ha).congr (fun _ hz => h.outside (ha.maps hz))
  exact h.top.unlink P.round P.disks P.unlink (Partner.emb_target ha sdiff_subset) hc
    S.unlink (h.components P.axis.shapes.capFace)

/-- The positive case keeps also the prescribed terminal satellite coordinates. -/
theorem top_isotopy (P : SatelliteInputs) (pos : S.Positive)
    (h : Nonempty (K.ext.π ≃* Zed)) :
    ∃ H : Motion false (sphere 4) ∅, Matches S H.last := by
  obtain ⟨g,hg⟩ := S.top_map P.axis P.top h
  obtain ⟨H,e⟩ := hg.isotopy P pos
  exact ⟨H,hg.top.congr e,(e.mono sdiff_subset).trans hg.outside,
    (image_congr (e.mono S.solid.maps.image_subset)).trans hg.companion⟩

end Satellite

/-- The positive assertions in Proposition 3.2. The inclusion formula
retains a generator, stronger than specifying only its cyclic subgroup. -/
structure SatelliteTopology (S : Satellite K w U D) : Prop where
  isotopy : Isotopic false (sphere 4) ∅ D.L U.L
  exterior : Homeomorphic D.X.pts U.X.pts
  complement : Homeomorphic D.O.pts U.O.pts
  surgery : Homeomorphic D.Y.pts U.Y.pts
  outside : Nonempty S.Outside
  marking : ∀ O : S.Outside, ∃ (k : Emb O.B D.X) (c : FreeGroup ι ≃* D.X.π),
    k.f = id ∧ Bijective k.π ∧
    (∀ x, c x = k.π ((O.i.equiv O.iso).symm (S.b x))) ∧
    MeridianBasis D.X D.u c ∧ IncludedGenerator K.ext D.X (c w)

variable {S : Satellite K w U D}

theorem SatelliteTopology.group (t : SatelliteTopology S) :
    ∃ b : FreeGroup ι ≃* D.X.π, MeridianBasis D.X D.u b ∧
      IncludedGenerator K.ext D.X (b w) := by
  obtain ⟨O⟩ := t.outside
  obtain ⟨_,b,_,_,_,m,h⟩ := t.marking O
  exact ⟨b,m,h⟩

theorem SatelliteTopology.image (t : SatelliteTopology S) :
    ∃ (b : FreeGroup ι ≃* D.X.π) (a : Emb K.ext D.X), MeridianBasis D.X D.u b ∧
      a.f = id ∧ a.π.range = zpowers (b w) := by
  obtain ⟨b,hb,ha⟩ := t.group
  obtain ⟨i,hi,e⟩ := ha.range
  exact ⟨b,i,hb,hi,e⟩

theorem Satellite.topology [Finite ι] (S : Satellite K w U D) (P : SatelliteInputs)
    (h : Nonempty (K.ext.π ≃* Zed)) : SatelliteTopology S := by
  obtain ⟨g,hg⟩ := S.top_map P.axis P.top h
  obtain ⟨x,o,y⟩ := hg.homeomorphisms P.axis P.surgery P.extension
  exact ⟨hg.unlink P,x.symm,o.symm,y.symm,S.outside P.axis P.surgery,
    S.companion_group_common P.axis P.cut h⟩

/-- Proposition 3.2, with the nontrivial-word restriction only on the converse. -/
theorem proposition_3_2 [Finite ι] (P : SatelliteInputs) (a : MeridianDuality)
    (S : Satellite K w U D) :
    (Nonempty (K.ext.π ≃* Zed) → SatelliteTopology S) ∧
    (w ≠ 1 → IsFreeGroup D.X.π → Nonempty (K.ext.π ≃* Zed)) :=
  ⟨S.topology P,S.cyclic_of_free P.axis P.surgery P.cut a⟩

end Brunnian
