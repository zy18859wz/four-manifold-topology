import SurfaceConcordance.EightDiskPatch
import SurfaceConcordance.SevenPatchCore

/-! The explicit marking and compact support supplied to the surgery argument. -/
noncomputable section
namespace SurfaceConcordance.DiskBundle.Double
open Band Band.Family Geometric Set Topology Manifold Filter CategoryTheory
open scoped Manifold ContDiff ComplexConjugate
set_option maxHeartbeats 2100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {E B X : Type} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace X]
    {π : C(E,B)} (D : Double π) (i : C(X,D.Total))

def Ready [ChartedSpace (Euc 2) E] [ChartedSpace (Euc 4) X] : Prop :=
  ∃ f : C(E,X), IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f ∧ i.comp f = D.lift level ∧
    ∃ h : (D.projection.comp i).comp f = π,
    (∀ e : E, let p := projectedHom π (D.projection.comp i) f h e
              let H := surfaceImage f e (Path.refl (f e))
              Function.Bijective p ∧ Function.Injective (FundamentalGroup.map f e) ∧
              H.map p = (D.character e).ker ∧ H = ((D.character e).comp p).ker ∧
              H.index = 2 ∧ H.Normal ∧ H ≠ ⊤) ∧
    ∃ (P : Patch f) (A : Set X) (v s : E) (u : Scale) (t : FundamentalGroup X (f s)),
      IsCompact A ∧ range P.P ⊆ A ∧ f v ∉ A ∧ f s ∈ A ∧ v ≠ s ∧ Adapted P (readout P) (reference u) A ∧
      IsCore (readout P) (reference u) (ContinuousMap.id X) f s (Path.refl _) t ∧
      t ∉ surfaceImage f s (Path.refl _) ∧
      ∃ (c : C(UnitAddCircle,E)) (odd : ∀ a,c (a + half) = D.deck (c a)),
        Function.Injective c ∧ s = c 0 ∧
        ∀ z ∈ strip, i (readout P (reference u z,0)) = D.bandRead c odd level z

theorem inside_core [T2Space E] [PathConnectedSpace E]
    (hi : IsEmbedding i) (f : C(E,X)) (F : i.comp f = D.lift level)
    (c : C(UnitAddCircle,E)) (odd : ∀ a,c (a + half) = D.deck (c a))
    (e : C(Reference × ℝ,X)) (b : Cylinder → Reference)
    (cmp : ∀ z ∈ strip, i (e (b z,0)) = D.bandRead c odd level z) :
    ∃ t : FundamentalGroup X (f (c 0)),
      IsCore e b (ContinuousMap.id X) f (c 0) (Path.refl _) t ∧
      t ∉ surfaceImage f (c 0) (Path.refl _) := by
  have ff (z) : i (f z) = D.lift level z := DFunLike.congr_fun F z
  have mid := cmp (0,0) ⟨mem_univ _,by norm_num,by norm_num⟩
  let r (a : I) := e (b (0,1-a.val),0)
  let k (a : I) := e (b (((a.val/2:ℝ):UnitAddCircle),0),0)
  have ar (a) : i (r a) = D.bandRadius c odd level a :=
    cmp (0,1-a.val) ⟨mem_univ _,by linarith [a.property.2],by linarith [a.property.1]⟩
  have ak (a) : i (k a) = D.centralLap c odd level a :=
    cmp (_,0) ⟨mem_univ _,by norm_num,by norm_num⟩
  let R : Path (f (c 0)) (e (b (0,0),0)) :=
    ⟨⟨r,hi.isInducing.continuous_iff.mpr (by rw [show i ∘ r = _ from funext ar]; exact
      (D.bandRadius c odd level).continuous)⟩,
      hi.injective ((ar 0).trans ((D.bandRadius c odd level).source.trans (ff _).symm)),
      hi.injective ((ar 1).trans ((D.bandRadius c odd level).target.trans mid.symm))⟩
  let L : Path (e (b (0,0),0)) (e (b (0,0),0)) :=
    ⟨⟨k,hi.isInducing.continuous_iff.mpr (by rw [show i ∘ k = _ from funext ak]; exact
      (D.centralLap c odd level).continuous)⟩,
      hi.injective ((ak 0).trans ((D.centralLap c odd level).source.trans mid.symm)),
      hi.injective ((ak 1).trans ((D.centralLap c odd level).target.trans mid.symm))⟩
  let a := ((Path.refl (f (c 0))).trans ((Path.refl (c 0)).map f.continuous)).trans R
  refine ⟨basedLoop (a.trans L) a,⟨c 0,Path.refl _,R,L,fun _ => rfl,fun _ => rfl,rfl⟩,?_⟩
  let φ := FundamentalGroup.mapOfEq i (x:=f (c 0)) (ff _)
  have carr : CarriesLoops i univ φ := by
    intro p q _ h
    unfold φ
    rw [FundamentalGroup.mapOfEq_apply]
    apply End.ext
    apply congrArg Path.Homotopic.Quotient.mk
    ext z
    exact h z
  have pa : Across i univ a (D.ray c odd level) :=
    Across.trans (Across.trans (fun _ => ⟨trivial,ff _⟩) (fun _ => ⟨trivial,ff _⟩))
      (fun z => ⟨trivial,ar z⟩)
  have lap : Across i univ L (D.centralLap c odd level) := fun z => ⟨trivial,ak z⟩
  intro h
  apply (D.band_label c odd level).1
  rw [carr.subgroup (subset_univ _) ff]
  exact ⟨_,h,carr.based (pa.trans lap) pa⟩

end SurfaceConcordance.DiskBundle.Double
