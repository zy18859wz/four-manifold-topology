module

public import Brunnian.EdgeCover.Rose
public import Brunnian.Bouquet.Main

/-!
# Maps taking geometric meridians once around the specified circles

Tracking the map itself allows restriction to any compact exterior.
A homeomorphism of pairs transports the map, including all the basing
choices. A preliminary disk isotopy realizes the prescribed labelling.
-/

@[expose] public section
noncomputable section
namespace Brunnian.EdgeCover
open Set Function CategoryTheory ContinuousMap FundamentalGroup Bouquet Appendix Pinch

variable {n m : ℕ} {L U : Link n m}

structure MeridianMap (L : Link n m) where
  b : L.Complement
  f : C(L.Complement,Rose m)
  base : f b = vertex m
  letter : ∀ i, ∃ μ, L.IsMeridian b i μ ∧ mapOfEq f base μ = loopClass (roseLoop i)

theorem compose_eq {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {x : X} {z : Z} (f : C(X,Y)) (g : C(Y,Z)) (h : g (f x) = z)
    (k : C(X,Z)) (hk : k x = z) (e : g.comp f = k) (μ : FundamentalGroup X x) :
    mapOfEq g h (FundamentalGroup.map f x μ) = mapOfEq k hk μ := by
  subst k
  unfold mapOfEq
  rw [MonoidHom.comp_apply,MonoidHom.comp_apply]
  have c : FundamentalGroup.map g (f x) (FundamentalGroup.map f x μ) =
      FundamentalGroup.map (g.comp f) x μ := by
    apply End.ext
    obtain ⟨μ⟩ := μ
    induction μ using Quotient.inductionOn
    rfl
  rw [c]

def MeridianMap.transport (d : MeridianMap U) (e : S (n+2) ≃ₜ S (n+2))
    (hc : ∀ i, e '' U.component i = L.component i) : MeridianMap L := by
  have hs : e '' U.support = L.support := by
    unfold Link.support
    rw [image_iUnion]
    exact iUnion_congr hc
  let k := Link.complementHomeomorph e hs
  let g := d.f.comp ⟨k.symm,k.symm.continuous⟩
  have h : g (k d.b) = vertex m := by simp [g,d.base]
  have v : g.comp ⟨k,k.continuous⟩ = d.f := by ext1 x; simp [g]
  refine ⟨k d.b,g,h,fun i => ?_⟩
  obtain ⟨μ,hμ,hf⟩ := d.letter i
  exact ⟨induced k d.b μ,Link.IsMeridian.transport e hs (hc i) hμ,
    (compose_eq ⟨k,k.continuous⟩ g h d.f d.base v μ).trans hf⟩

theorem pair_labelled (disks : FiniteDiskTheorem) (hn : 1 ≤ n) (hU : U.IsUnlink)
    (e : S (n+2) ≃ₜ S (n+2)) (he : e '' L.support = U.support) :
    ∃ k : S (n+2) ≃ₜ S (n+2), ∀ i, k '' (roundLink n m).component i = L.component i := by
  obtain ⟨σ,hσ⟩ := Link.permutes_components e he hn
  obtain ⟨H,h⟩ := Link.match_unlinks disks (roundLink_unlink n m) hU σ
  refine ⟨(H.atTime 1).toHomeomorph.trans e.symm,fun i => ?_⟩
  have eq : (e.symm ∘ H.atTime 1) '' (roundLink n m).component i =
      e.symm '' (H.atTime 1 '' (roundLink n m).component i) := (image_image e.symm (H.atTime 1) ((roundLink n m).component i)).symm
  change (e.symm ∘ H.atTime 1) '' _ = _
  rw [eq,h,← hσ,image_image]
  simp

theorem MeridianMap.meridian_epi (d : MeridianMap L) : L.HasMeridionalEpi := by
  obtain ⟨χ,hχ⟩ := rose_basis m
  let p := χ.toMonoidHom.comp (mapOfEq d.f d.base)
  have r (i) : ∃ μ, L.IsMeridian d.b i μ ∧ p μ = FreeGroup.of i := by
    obtain ⟨μ,hμ,v⟩ := d.letter i
    exact ⟨μ,hμ,(congrArg χ v).trans (hχ i)⟩
  exact ⟨d.b,p,surjective_letters (fun i => (r i).imp fun _ h => h.2),r⟩

theorem MeridianMap.isomorphism (d : MeridianMap L) (hn : 1 ≤ n)
    (w : L.Complement ≃ₕ Wedge (clusterBase n m) (Fin m)) :
    Bijective (mapOfEq d.f d.base) := by
  obtain ⟨q,hq⟩ := generators_of_wedge hn w d.b
  obtain ⟨χ,hχ⟩ := rose_basis m
  let p := χ.toMonoidHom.comp (mapOfEq d.f d.base)
  have hv : Surjective p := by
    apply surjective_letters
    intro i
    obtain ⟨μ,_,v⟩ := d.letter i
    exact ⟨μ,(congrArg χ v).trans (hχ i)⟩
  have hb := bijective_of_rank_bound hq hv
  refine ⟨fun _ _ e => hb.1 (congrArg χ e),fun g => ?_⟩
  obtain ⟨μ,a⟩ := hv (χ g)
  exact ⟨μ,χ.injective a⟩

theorem MeridianMap.smooth_basis (d : MeridianMap L) (hn : 1 ≤ n)
    (w : L.Complement ≃ₕ Wedge (clusterBase n m) (Fin m)) (x : L.Complement) :
    ∃ e : FreeGroup (Fin m) ≃* FundamentalGroup L.Complement x,
      ∀ i, L.SmoothMeridian x i (e (FreeGroup.of i)) :=
  basis_of_epi ((L.smoothEpi_iff hn).mpr d.meridian_epi)
    (generators_of_wedge hn w) (joined_of_wedge hn w) x

end Brunnian.EdgeCover
