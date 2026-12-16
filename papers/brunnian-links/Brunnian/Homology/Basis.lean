module

public import Brunnian.Homology.Meridians
public import Brunnian.Links.Characters
public import Brunnian.Links.Normal
public import Brunnian.Background.VanKampen

/-!
# Meridian bases of integral first homology

This result applies to an arbitrary finite sphere link. It does not
assert or require a free fundamental group. The generators of singular
homology may be chosen independently on the different product faces.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function Multiplicative KnotUnits SphereTopology

variable {ι : Type} {M N : Four} {u v : ι → V → V}

/-- Existence of meridians, and freeness on every choice after abelianization. -/
structure AbelianMeridians (M : Four) (u : ι → V → V) : Prop where
  exists_family : ∃ x : ι → M.π, ∀ i, Meridian M (u i) (x i)
  basis : ∀ x : ι → M.π, (∀ i, Meridian M (u i) (x i)) →
    ∃ e : Group.Abelianization (FreeGroup ι) ≃* Group.Abelianization M.π,
      ∀ i, e (Group.Abelianization.of (FreeGroup.of i)) = Group.Abelianization.of (x i)

/-- A basis of the integral singular homology group for *every* sign choice. -/
structure IntegralMeridians (M : Four) (u : ι → V → V) : Prop where
  generators : ∃ w : ι → M.H₁, ∀ i, FaceGenerator M (u i) (w i)
  basis : ∀ w : ι → M.H₁, (∀ i, FaceGenerator M (u i) (w i)) →
    ∃ e : (ι →₀ ℤ) ≃+ M.H₁, ∀ i, e (Finsupp.single i 1) = w i

theorem AbelianMeridians.transport (b : AbelianMeridians M u)
    (j : Emb M N) (hj : Bijective j.π) (seams : ∀ i, IsEmb (u i) seam M.pts)
    (e : ∀ i, EqOn (j.f ∘ u i) (v i) seam) : AbelianMeridians N v := by
  constructor
  · obtain ⟨x,hx⟩ := b.exists_family
    exact ⟨j.π ∘ x,fun i => ((hx i).map j).congr (e i)⟩
  · intro y hy
    let r := j.equiv hj
    obtain ⟨a,h⟩ := b.basis (r.symm ∘ y)
      (fun i => Meridian.reflect j hj (e i) (seams i) (hy i))
    refine ⟨a.trans r.abelianizationCongr,fun i => ?_⟩
    rw [MulEquiv.trans_apply,h i,comp_apply]
    change Group.Abelianization.of (r (r.symm (y i))) = _
    rw [r.apply_symm_apply]

theorem FaceGenerator.realize (H : FirstHurewicz) {x : M.π} {t : V → V} {w : M.H₁}
    (m : Meridian M t x) (h : FaceGenerator M t w) :
    ∃ y, Meridian M t y ∧ (H.iso M (Group.Abelianization.of y)).toAdd = w := by
  rcases h.signed m H with eq|eq
  · exact ⟨x,m,congrArg Multiplicative.toAdd eq.symm⟩
  · have hinv : Meridian M t x⁻¹ := by
      obtain ⟨D,j,e,hD,hj,rfl⟩ := m
      exact ⟨D,j,(MulEquiv.inv Zed).trans e,hD,hj,by simp⟩
    exact ⟨x⁻¹,hinv,by rw [map_inv,map_inv]; exact congrArg Multiplicative.toAdd eq.symm⟩

theorem AbelianMeridians.integral (b : AbelianMeridians M u)
    (H : FirstHurewicz) : IntegralMeridians M u := by
  obtain ⟨x,hx⟩ := b.exists_family
  refine ⟨⟨fun i => (H.iso M (Group.Abelianization.of (x i))).toAdd,
    fun i => (hx i).face_generator H⟩,fun w hw => ?_⟩
  choose y hy ey using fun i => (hw i).realize H (hx i)
  obtain ⟨a,ha⟩ := b.basis y hy
  let z : FreeAbelianGroup ι ≃+ M.H₁ := MulEquiv.toAdditiveLeft (a.trans (H.iso M))
  let f := FreeAbelianGroup.equivFinsupp ι
  refine ⟨f.symm.trans z,fun i => ?_⟩
  have fi : f (FreeAbelianGroup.of i) = Finsupp.single i 1 := by
    simp [f,FreeAbelianGroup.toFinsupp]
  rw [AddEquiv.trans_apply,← fi,f.symm_apply_apply]
  change (H.iso M (a (Group.Abelianization.of (FreeGroup.of i)))).toAdd = w i
  rw [ha,ey]

variable [Finite ι]

theorem LinkData.abelian_meridians (D : LinkData ι)
    (p : ExcisionInputs) (a : MeridianDuality) : AbelianMeridians D.X D.u :=
  ⟨D.meridians_exist sphere_two,fun _ h => abelianization_basis
    (D.normal_generation p (standard_caps sphere_two) sphere_four h)
    (PeripheralEnds.duals a D h)⟩

theorem LinkData.surgery_embedding (D : LinkData ι) (p : ExcisionInputs) :
    ∃ i : Emb D.X D.Y, Bijective i.π ∧ ∀ j, EqOn (i.f ∘ D.u j) (D.v j) seam := by
  let std := standard_handle sphere_two
  obtain ⟨A,k,hA,hk,bk⟩ := drill_handles p std D.surgery.old
  obtain ⟨q,hq,hl,_⟩ := D.outside.inverse_exists
  have d : IsDiff q D.X.pts A.pts := by rw [hA]; exact hq
  let j := Emb.ofMap _ _ d.toIsEmb
  refine ⟨k.comp j,bk.comp (j.bijective d),fun i z hz => ?_⟩
  change k.f (q (D.u i z)) = D.v i z
  have h : D.v i z ∈ drill handle D.Y.pts D.v :=
    hA.le ((D.surgery.old.seam_emb std hA i).maps hz)
  rw [hk,id_eq,← D.surgery.seamEq i z hz,hl h]

namespace Paper

theorem abelian_meridian_bases (v : CollaredVanKampen) (a : AlexanderCharacter)
    (D : LinkData ι) :
    AbelianMeridians D.X D.u ∧ AbelianMeridians D.O D.u ∧ AbelianMeridians D.Y D.v := by
  have p := standard_excision v
  have b := D.abelian_meridians p (MeridianDuality.of_character sphere_two sphere_four p a)
  obtain ⟨k,e,bk⟩ := PeripheralEnds.open_inclusion D
  obtain ⟨j,bj,hj⟩ := D.surgery_embedding p
  exact ⟨b,b.transport k bk D.peripheral (fun _ => by rw [e,id_comp]; exact fun _ _ => rfl),
    b.transport j bj D.peripheral hj⟩

theorem integral_meridian_bases (v : CollaredVanKampen) (a : AlexanderCharacter)
    (H : FirstHurewicz) (D : LinkData ι) :
    IntegralMeridians D.X D.u ∧ IntegralMeridians D.O D.u ∧ IntegralMeridians D.Y D.v := by
  obtain ⟨b,k,j⟩ := abelian_meridian_bases v a D
  exact ⟨b.integral H,k.integral H,j.integral H⟩

end Paper
end Brunnian
