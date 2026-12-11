import SurfaceConcordance.GraphSixFixed
import SurfaceConcordance.DualMarking

/-! Transport the two sheets of the fixed cover across an ambient homeomorphism.
Only the final map must be a homeomorphism. The intermediate maps of its
homotopy to the identity may be arbitrary. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cyclic
open Topology Set
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {S : Type} [TopologicalSpace S] {f : C(S,N)}

theorem carry_nonsep (h : N ≃ₜ N) (conn : IsPathConnected (range f)ᶜ) :
    IsPathConnected (range ((homeoMap h).comp f))ᶜ := by
  have e : (range ((homeoMap h).comp f))ᶜ = h '' (range f)ᶜ := by
    ext y
    obtain ⟨x,rfl⟩ := h.surjective y
    constructor
    · intro hn
      refine ⟨x,?_,rfl⟩
      rintro ⟨z,rfl⟩
      exact hn ⟨z,rfl⟩
    · rintro ⟨u,hu,he⟩ ⟨z,hz⟩
      exact hu ⟨z,h.injective (hz.trans he.symm)⟩
  rw [e]
  exact conn.image h.continuous

/-- The terminal sheet is obtained by homotopy lifting from the supplied
initial lift. The free involution gives the other sheet on the entire image. -/
theorem carry_split [CompactSpace S] (h : N ≃ₜ N)
    (H : (ContinuousMap.id N).Homotopy (homeoMap h)) (ef : IsClosedEmbedding f)
    (lift : ∃ l : C(S,LiftN), IsClosedEmbedding l ∧ (∀ z, projection (l z) = f z) ∧
      projection ⁻¹' range f = range l ∪ range (invol.comp l) ∧
      Disjoint (range l) (range (invol.comp l))) :
    ∃ j : C(S,LiftN), IsClosedEmbedding j ∧
      (∀ z, projection (j z) = ((homeoMap h).comp f) z) ∧
      projection ⁻¹' range ((homeoMap h).comp f) = range j ∪ range (invol.comp j) ∧
      Disjoint (range j) (range (invol.comp j)) := by
  obtain ⟨l,_,lp,_⟩ := lift
  let P : C(I × S,N) := ⟨fun z => H (z.1,f z.2),
    H.continuous.comp (continuous_fst.prodMk (f.continuous.comp continuous_snd))⟩
  have zero (z : S) : P (0,z) = projection (l z) :=
    (H.apply_zero (f z)).trans (lp z).symm
  let L := cover.liftHomotopy P l zero
  let j : C(S,LiftN) := ⟨fun z => L (1,z),
    L.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have jp (z : S) : projection (j z) = ((homeoMap h).comp f) z :=
    (congrFun (cover.liftHomotopy_lifts P l zero) (1,z)).trans (H.apply_one (f z))
  have fi : Function.Injective ((homeoMap h).comp f) := h.injective.comp ef.injective
  have ji : Function.Injective j := fun x y e => fi
    ((jp x).symm.trans ((congrArg projection e).trans (jp y)))
  refine ⟨j,j.continuous.isClosedEmbedding ji,jp,?_,?_⟩
  · ext z
    constructor
    · rintro ⟨x,e⟩
      rcases (fibers (j x) z).mp ((jp x).trans e) with eq|eq
      · exact .inl ⟨x,eq.symm⟩
      · exact .inr ⟨x,eq.symm⟩
    · rintro (⟨x,rfl⟩|⟨x,rfl⟩) <;> exact ⟨x,(jp x).symm⟩
  · rw [disjoint_left]
    rintro _ ⟨x,rfl⟩ ⟨y,e⟩
    have r : y = x := fi ((jp y).symm.trans ((congrArg projection e).trans (jp x)))
    subst y
    exact invol_free _ e

theorem carry_split_homotopic [CompactSpace S] (h : N ≃ₜ N)
    (H : (ContinuousMap.id N).Homotopic (homeoMap h)) (ef : IsClosedEmbedding f)
    (lift : ∃ l : C(S,LiftN), IsClosedEmbedding l ∧ (∀ z, projection (l z) = f z) ∧
      projection ⁻¹' range f = range l ∪ range (invol.comp l) ∧
      Disjoint (range l) (range (invol.comp l))) :
    ∃ j : C(S,LiftN), IsClosedEmbedding j ∧
      (∀ z, projection (j z) = ((homeoMap h).comp f) z) ∧
      projection ⁻¹' range ((homeoMap h).comp f) = range j ∪ range (invol.comp j) ∧
      Disjoint (range j) (range (invol.comp j)) := by
  obtain ⟨J⟩ := H
  exact carry_split h J ef lift

end SurfaceConcordance.GraphBuild.Cyclic
