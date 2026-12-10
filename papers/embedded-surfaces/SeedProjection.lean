import VerticalAxis
import EmbeddedSurfaces.Algebra.SeedIntersections

/-! Knot-factor projections and the midpoint stabilizer of each seed. -/
namespace EmbeddedSurfaces.VerticalSeed
open Alexander Amalgam DoubleEmbedding SurgerySpan RecognizedTower MulAction
universe u v
local notation "Z" => Multiplicative ℤ
local notation "turn" => Multiplicative.ofAdd (1:ℤ)
variable {U : Type v} [Group U] {a k : MarkedGroup.{u}} (f : Horizontal U a)
  (C : Subgroup U) (γ : Z ≃* C) (kn : KnotDatum k)

private theorem match_edge : ((powers k.mark).comp a.mark.character).comp (l f C γ) =
    (MonoidHom.fst k.carrier Z).comp (j (k := k)) :=
  MonoidHom.ext fun z => congrArg (powers k.mark) (Rim.character_oldEdge a.mark _ _
    (Group.Abelianization.commutator_le_ker _ (f.derived _)) z)

def projection : amb (k := k) f C γ →* k.carrier :=
  lift _ _ _ _ (match_edge (k := k) f C γ)

theorem project_horizontal (x : U) : projection (k := k) f C γ (leftElt f C γ x) = 1 := by
  rw [projection,leftElt,lift_left]
  change powers k.mark (a.mark.character (f.ι x)) = 1
  rw [show a.mark.character (f.ι x) = 1 from Group.Abelianization.commutator_le_ker _ (f.derived x),map_one]

theorem project_leaf (kz : k.carrier × Z) : projection f C γ (J f C γ kz) = kz.1 := lift_right ..

def count : Extension C →* Z := OddDouble.extend C 1 turn (fun _ => Commute.all ..)
def forget : Extension C →* U := OddDouble.extend C (MonoidHom.id U) 1 (fun _ => Commute.one_right _)

theorem project_extension (x : Extension C) :
    projection f C γ (extension f C γ kn x) = kn.longitude ^ (count C x).toAdd := by
  suffices he : (projection f C γ).comp (extension f C γ kn) = (zpowersHom _ kn.longitude).comp (count C) by
    exact DFunLike.congr_fun he x
  apply Monoid.PushoutI.hom_ext_nonempty
  rintro (_|_) <;> apply MonoidHom.ext
  · intro u
    change projection f C γ (extension f C γ kn (incl C u)) = kn.longitude ^ (count C (incl C u)).toAdd
    rw [extension_base,show projection f C γ (L f C γ (f.ι u)) = 1 from project_horizontal f C γ u,count,OddDouble.extend_incl]
    exact (zpow_zero _).symm
  · rintro ⟨b,n⟩
    change projection f C γ (extension f C γ kn (right _ _ (b,n))) = kn.longitude ^ (count C (right _ _ (b,n))).toAdd
    rw [extension_leaf,project_leaf,count,OddDouble.extend_product]
    change _ = kn.longitude ^ ((1:Z) * turn ^ n.toAdd).toAdd
    simp

theorem forget_extension (x : Extension C) :
    Rim.toOld a.mark k.mark (h f C γ) (f.central _) (extension f C γ kn x) = f.ι (forget C x) := by
  let r := Rim.toOld a.mark k.mark (h f C γ) (f.central _)
  suffices he : r.comp (extension f C γ kn) = f.ι.comp (forget C) by
    exact DFunLike.congr_fun he x
  apply Monoid.PushoutI.hom_ext_nonempty
  rintro (_|_) <;> apply MonoidHom.ext
  · intro u
    change r (extension f C γ kn (incl C u)) = f.ι (forget C (incl C u))
    rw [extension_base,forget,OddDouble.extend_incl]; exact retract_left ..
  · rintro ⟨b,n⟩
    change r (extension f C γ kn (right _ _ (b,n))) = f.ι (forget C (right _ _ (b,n)))
    rw [extension_leaf,forget,OddDouble.extend_product,one_zpow,mul_one]
    change l f C γ ((Rim.projEdge k.mark) (kn.longitude ^ n.toAdd,γ.symm b)) = f.ι b
    change a.mark.meridian ^ (k.mark.character (kn.longitude ^ n.toAdd)).toAdd * f.ι (w C γ) ^ (γ.symm b).toAdd = _
    rw [map_zpow,show k.mark.character kn.longitude = 1 from Group.Abelianization.commutator_le_ker _ kn.nullHomology,
      one_zpow,show (1:Z).toAdd = 0 from rfl,zpow_zero,one_mul,← map_zpow,marked_power]

theorem even_project (s : DoubleEmbedding.Double C) : projection f C γ ((even f C γ kn).ι s) = 1 := by
  suffices he : (projection f C γ).comp (even f C γ kn).ι = 1 by exact DFunLike.congr_fun he s
  apply Monoid.PushoutI.hom_ext_nonempty
  rintro (_|_) <;> apply MonoidHom.ext
  · intro u
    change projection f C γ (extension f C γ kn (DoubleEmbedding.embed C (left C.subtype C.subtype u))) = 1
    rw [embed_left,extension_base]
    exact project_horizontal f C γ u
  · intro u
    change projection f C γ (extension f C γ kn (DoubleEmbedding.embed C (right C.subtype C.subtype u))) = 1
    simp only [embed_right,MulAut.conj_apply,map_mul,map_inv,extension_base,
      show projection f C γ (L f C γ (f.ι u)) = 1 from project_horizontal f C γ u,mul_one,mul_inv_cancel]

theorem product_to_edge {g : amb (k := k) f C γ} (fixed : g • mid (k := k) f C γ = mid f C γ)
    (zero : projection f C γ g = 1) : g ∈ lattice f C γ := by
  obtain ⟨⟨p,z⟩,rfl⟩ := (show stabilizer _ (mid (k := k) f C γ) = (J f C γ).range from Segment.target_stabilizer ..) ▸ mem_stabilizer_iff.mpr fixed
  rw [project_leaf] at zero
  change p = 1 at zero
  subst p
  exact ⟨(1,z),(edge_identification (l f C γ) (j (k := k)) (1,z)).trans (by simp [RimSurgery.knotEdge])⟩

variable (W : Subgroup U) (η : Z ≃* W) {k₂ : MarkedGroup.{u}} (kn₂ : KnotDatum k₂)

theorem total_count (p : OddDouble.Ambient C W) : SeedIntersections.totalExponent C W p =
    count C (forget (W.map (incl C)) p) * count (W.map (incl C)) p := by
  let V := W.map (incl C)
  suffices he : SeedIntersections.totalExponent C W =
      (count C).comp (forget V) * count V by exact DFunLike.congr_fun he p
  apply Monoid.PushoutI.hom_ext_nonempty
  rintro (_|_) <;> apply MonoidHom.ext
  · intro u
    change SeedIntersections.totalExponent C W (incl V u) = count C (forget V (incl V u)) * count V (incl V u)
    unfold SeedIntersections.totalExponent
    simp only [forget,count,OddDouble.extend_incl,MonoidHom.one_apply,MonoidHom.id_apply,mul_one]
    rfl
  · rintro ⟨c,n⟩
    change SeedIntersections.totalExponent C W (right _ _ (c,n)) = count C (forget V (right _ _ (c,n))) * count V (right _ _ (c,n))
    unfold SeedIntersections.totalExponent
    simp only [forget,count,OddDouble.extend_product,one_zpow,mul_one,MonoidHom.id_apply,MonoidHom.one_apply,one_mul]
    rfl

set_option maxHeartbeats 800000 in
theorem odd_project_of_fixed (s : OddDouble.Surface C W)
    (fixed : extension (afterFirst f C γ kn) (W.map (incl C)) (secondCoordinate C W η) kn₂ (OddDouble.embed C W s) • (T₂ (k₂ := k₂) f C γ kn W η).tgt (e₂ (k₂ := k₂) f C γ kn W η) =
        (T₂ (k₂ := k₂) f C γ kn W η).tgt (e₂ (k₂ := k₂) f C γ kn W η)) :
    projection (afterFirst f C γ kn) (W.map (incl C)) (secondCoordinate C W η)
      ((odd f C γ kn W η kn₂).ι s) = 1 := by
  let b := PreliminarySpectrum.rim a k (h f C γ) (f.central _)
  let f' := afterFirst f C γ kn
  let V := W.map (incl C)
  let γ' := secondCoordinate C W η
  let ηs := OddDouble.embed C W s
  let g : amb (k := k₂) f' V γ' := (odd f C γ kn W η kn₂).ι s
  have atv : g ∈ stabilizer (amb (k := k₂) f' V γ') (mid (k := k₂) f' V γ') := mem_stabilizer_iff.mpr fixed
  rw [show stabilizer _ (mid (k := k₂) f' V γ') = (J f' V γ').range from Segment.target_stabilizer ..] at atv
  obtain ⟨⟨x,z⟩,hx⟩ := atv
  have hg : k₂.mark.character x = 1 := by
    have h' := Group.Abelianization.commutator_le_ker (k₂.mark.character.comp (projection f' V γ')) ((odd f C γ kn W η kn₂).derived s)
    change k₂.mark.character (projection f' V γ' g) = 1 at h'
    rwa [← hx,project_leaf] at h'
  have hr := forget_extension f' V γ' kn₂ ηs
  change Rim.toOld b.mark k₂.mark _ _ g = _ at hr
  rw [← hx] at hr
  change b.mark.meridian ^ (k₂.mark.character x).toAdd * f'.ι (w V γ') ^ z.toAdd = f'.ι (forget V ηs) at hr
  rw [hg,show (1:Z).toAdd = 0 from rfl,zpow_zero,one_mul,← map_zpow] at hr
  have hv : forget V ηs ∈ V := (f'.faithful hr) ▸ V.zpow_mem (γ' turn).property _
  obtain ⟨u,_,hu⟩ := hv
  have hcount := SeedIntersections.seed_in_kernel C W (show ηs ∈ (OddDouble.embed C W).range from ⟨s,rfl⟩)
  change SeedIntersections.totalExponent C W ηs = 1 at hcount
  rw [total_count,← hu,show count C (incl C u) = 1 from OddDouble.extend_incl ..,one_mul] at hcount
  change projection f' V γ' (extension f' V γ' kn₂ ηs) = 1
  rw [project_extension,hcount]
  exact zpow_zero _

end EmbeddedSurfaces.VerticalSeed
