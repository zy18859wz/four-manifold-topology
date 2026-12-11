import SurfaceConcordance.GlueMove
import SurfaceConcordance.ImageCircles
import SurfaceConcordance.JetNormal

/-! Pulling a track away from a ball by an ambient motion. The inverse of
the last map moves the entire trace, preserving the endpoints. -/
noncomputable section
namespace SurfaceConcordance.Sum.Glue
open Geometric Set Topology
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u

open Manifold
section
variable {E F H K P Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace P] [TopologicalSpace Y]
    [ChartedSpace H P] [ChartedSpace K Y]
    {J : ModelWithCorners ℝ E H} {L : ModelWithCorners ℝ F K}

/-- Normal surjectivity is unchanged by a diffeomorphism of the target.
The two Jacobians are taken at the same point, using the coincidence. -/
theorem apply_normal {a b : P → Y} {z : P} (d : Diffeomorph L L Y Y ∞)
    (eq : a z = b z) (ha : ContMDiff J L ∞ a) (hb : ContMDiff J L ∞ b)
    (reg : NormalSurjective J L a b z) :
    NormalSurjective J L (d ∘ a) (d ∘ b) z := by
  have onto := Jet.surjective_section (d.contMDiff (a z))
    (d.symm.contMDiff (d (a z))) (d.symm_apply_apply _)
    (Filter.Eventually.of_forall (fun y => d.apply_symm_apply y))
  intro w
  obtain ⟨r,hr⟩ := onto w
  obtain ⟨v,hv⟩ := reg r
  have da := mfderiv_comp_apply z (d.mdifferentiable (by simp) (a z))
    (ha.mdifferentiable (by simp) z) v
  have db := mfderiv_comp_apply_of_eq z (d.mdifferentiable (by simp) (a z))
    (hb.mdifferentiable (by simp) z) eq.symm v
  have e : (show F from mfderiv L L d (a z)
      (mfderiv J L a z v - (show TangentSpace L (a z) from mfderiv J L b z v))) = w :=
    (congrArg (fun t : F => (show F from mfderiv L L d (a z) t)) hv).trans hr
  erw [map_sub,← da,← db] at e
  exact ⟨v,e⟩
end

variable {X S : Type*} [TopologicalSpace X] [TopologicalSpace S]
    {f g : C(S,X)} (A : Track f g)

section
variable (d : X ≃ₜ X) (hf : ∀ z,d (f z) = f z) (hg : ∀ z,d (g z) = g z)

def post : Track f g where
  map := ⟨fun z => (d (A.map z).1,(A.map z).2),
    (d.continuous.comp A.map.continuous.fst).prodMk A.map.continuous.snd⟩
  bottom := A.bottom.mono fun _ h z => by simp [h z,hf]
  top := A.top.mono fun _ h z => by simp [h z,hg]
  interior := A.interior

theorem post_eq (u v : S × I) :
    (post A d hf hg).map u = (post A d hf hg).map v ↔ A.map u = A.map v :=
  ⟨fun e => Prod.ext (d.injective (congrArg Prod.fst e)) (by have h := congrArg Prod.snd e; exact h),
    fun e => congrArg (fun w : X × I => (d w.1,w.2)) e⟩

/-- The source pair is unchanged pointwise. -/
def postPairs : OrderedDouble A.map ≃ₜ OrderedDouble (post A d hf hg).map :=
  (Homeomorph.refl ((S × I) × (S × I))).subtype
    (fun z => and_congr_right fun _ => (post_eq A d hf hg z.1 z.2).symm)

def postInclusion : Sphere.Inclusion A.map (post A d hf hg).map where
  pair := postPairs A d hf hg
  embedding := (postPairs A d hf hg).isEmbedding
  clopen := by rw [(postPairs A d hf hg).surjective.range_eq]; exact isClopen_univ
  swap _ := rfl

theorem post_total [T2Space S] : totalCrossings (post A d hf hg) = totalCrossings A :=
  (ENat.card_congr ((postInclusion A d hf hg).allEquiv (postPairs A d hf hg).surjective)).symm
end

variable {H : Type*} [TopologicalSpace H] (J : ModelWithCorners ℝ (Euc 4) H)
    [ChartedSpace H X] [IsManifold J ∞ X]
    {K : Set (SmoothInterior.space J X)} {e₀ e₁ : C(UnitDisk 4,SmoothInterior.space J X)}
    {Φ : I → Diffeomorph J J X X ∞}

namespace Moves
variable (m : Moves J K e₀ e₁ Φ)

include m in
theorem fixed (t : I) (x : X) (hx : x ∈ (SmoothInterior.inclusion J X) '' K) :
    Φ t x = x := by
  obtain ⟨V,_,_,sub,eq⟩ := m.2.2.2
  exact eq _ _ (sub (.inl hx))

include m in
theorem inverse_fixed (x : X) (hx : x ∈ (SmoothInterior.inclusion J X) '' K) :
    (Φ 1).symm x = x :=
  (Φ 1).injective (((Φ 1).apply_symm_apply _).trans (m.fixed J 1 x hx).symm)

include m in
theorem inverse_misses {x : X} (hx : x ∉ range ((SmoothInterior.inclusion J X).comp e₁)) :
    (Φ 1).symm x ∉ range ((SmoothInterior.inclusion J X).comp e₀) := by
  rintro ⟨y,h⟩
  exact hx ⟨y,(m.2.2.1 y).symm.trans ((congrArg (Φ 1) h).trans ((Φ 1).apply_symm_apply x))⟩

variable (hf : range f ⊆ (SmoothInterior.inclusion J X) '' K)
    (hg : range g ⊆ (SmoothInterior.inclusion J X) '' K)

def pull : Track f g :=
  post A (Φ 1).symm.toHomeomorph
    (fun z => m.inverse_fixed J _ (hf (mem_range_self z)))
    (fun z => m.inverse_fixed J _ (hg (mem_range_self z)))

theorem pull_avoids
    (off : ∀ z,(A.map z).1 ∉ range ((SmoothInterior.inclusion J X).comp e₁)) :
    ∀ z,((m.pull A J hf hg).map z).1 ∉ range ((SmoothInterior.inclusion J X).comp e₀) :=
  fun z => m.inverse_misses J (off z)

theorem pull_total [T2Space S] : totalCrossings (m.pull A J hf hg) = totalCrossings A :=
  post_total _ _ _ _

theorem pull_family : ∃ T : I → Track f g,
    (Continuous fun w : I × S × I => (T w.1).map w.2) ∧
    T 0 = m.pull A J hf hg ∧ T 1 = A ∧
    ∀ r u v,(T r).map u = (T r).map v ↔ A.map u = A.map v := by
  let B := m.pull A J hf hg
  let T (r : I) := post B (Φ r).toHomeomorph
    (fun z => m.fixed J _ _ (hf (mem_range_self z)))
    (fun z => m.fixed J _ _ (hg (mem_range_self z)))
  have ext : ∀ C D : Track f g, (∀ z, C.map z = D.map z) → C = D := by
    rintro ⟨c,_,_,_⟩ ⟨d,_,_,_⟩ h
    have eq : c = d := DFunLike.ext _ _ h
    subst d
    rfl
  refine ⟨T,?_,ext _ _ fun z => ?_,ext _ _ fun z => ?_,?_⟩
  · have c := B.map.continuous.comp (continuous_snd (X:=I))
    exact (m.1.continuous.comp (continuous_fst.prodMk c.fst)).prodMk c.snd
  · exact Prod.ext (m.2.1 _) rfl
  · exact Prod.ext ((Φ 1).apply_symm_apply _) rfl
  · intro r u v
    unfold T B pull
    rw [post_eq,post_eq]

theorem pull_rel : RelEnds (m.pull A J hf hg) A := by
  obtain ⟨T,c,a,b,_⟩ := m.pull_family A J hf hg
  exact ⟨T,c,a,b⟩

/-- Preservation of the individual double-coset label, for any prescribed
initial lift. The double points on the two tracks are the same source pair. -/
theorem pull_label {E : Type*} [TopologicalSpace E] [PathConnectedSpace E]
    (p : C(E,X)) (v : E) (hp : IsCoveringMap (p : E → X)) (F : C(S,E))
    (hF : (p : E → X) ∘ F = f) (z : OrderedDouble A.map)
    (z' : OrderedDouble (m.pull A J hf hg).map) (same : z'.val = z.val) :
    SpatialCount.mapLabel p v (m.pull A J hf hg).map
      ((m.pull A J hf hg).liftFrom p hp F hF)
      ((m.pull A J hf hg).liftFrom_projects p hp F hF) z' =
      SpatialCount.mapLabel p v A.map (A.liftFrom p hp F hF) (A.liftFrom_projects p hp F hF) z := by
  obtain ⟨T,c,b,a,e⟩ := m.pull_family A J hf hg
  let L := Track.familyLift p hp F hF T c
  have proj := Track.familyLift_projects p hp F hF T c
  let point (u : S × I) : C(I,E) := ⟨fun r => L (r,u),
    L.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have agree (r) : p (point z.val.1 r) = p (point z.val.2 r) :=
    (proj (r,z.val.1)).trans ((congrArg Prod.fst
      ((e r z.val.1 z.val.2).mpr z.property.2)).trans (proj (r,z.val.2)).symm)
  letI := chart_locallyPathConnected (M:=I) (𝓡∂ 1)
  have lc := fiberPairLabel_locallyConstant p v (point z.val.1) (point z.val.2) agree
  have eq := lc.apply_eq_of_preconnectedSpace 0 1
  have bot (u) : point u 0 = (m.pull A J hf hg).liftFrom p hp F hF u :=
    congrArg (fun D : Track f g => D.liftFrom p hp F hF u) b
  have top (u) : point u 1 = A.liftFrom p hp F hF u :=
    congrArg (fun D : Track f g => D.liftFrom p hp F hF u) a
  unfold SpatialCount.mapLabel
  simp only [bot,top] at eq
  simp only [same]
  exact eq

variable [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ∞ S]

theorem pull_immerses (t : I)
    (ha : IsImmersion (𝓡 2) J ∞ (fun z => (A.map (z,t)).1)) :
    IsImmersion (𝓡 2) J ∞ (fun z => ((m.pull A J hf hg).map (z,t)).1) :=
  ha.comp_diffeomorph (Φ 1).symm

theorem pull_embeds (t : I)
    (ha : IsSmoothEmbedding (𝓡 2) J ∞ (fun z => (A.map (z,t)).1)) :
    IsSmoothEmbedding (𝓡 2) J ∞ (fun z => ((m.pull A J hf hg).map (z,t)).1) :=
  ⟨m.pull_immerses A J hf hg t ha.isImmersion,
    (Φ 1).symm.toHomeomorph.isEmbedding.comp ha.isEmbedding⟩
end Moves

section
variable [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X] [IsManifold (𝓡 4) ∞ X]
    [IsManifold (𝓡 2) ∞ S]
    {U : Set (SmoothInterior.space (𝓡 4) X)}
    {b₀ b₁ : C(UnitDisk 4,SmoothInterior.space (𝓡 4) X)}
    {Ψ : I → Diffeomorph (𝓡 4) (𝓡 4) X X ∞}
    (m : Moves (𝓡 4) U b₀ b₁ Ψ)
    (hf : range f ⊆ (SmoothInterior.inclusion (𝓡 4) X) '' U)
    (hg : range g ⊆ (SmoothInterior.inclusion (𝓡 4) X) '' U)

theorem Moves.pull_generic (reg : Generic A) :
    Generic (m.pull A (𝓡 4) hf hg) := by
  let d := (Ψ 1).symm.prodCongr (Diffeomorph.refl (𝓡∂ 1) I ∞)
  refine ⟨d.contMDiff.comp reg.1,?_⟩
  intro z
  have e : A.map z.val.1 = A.map z.val.2 := d.injective z.property.2
  exact apply_normal d (a:=A.map ∘ Prod.fst) (b:=A.map ∘ Prod.snd)
    (z:=z.val) e (reg.1.comp contMDiff_fst) (reg.1.comp contMDiff_snd)
    (reg.2 ⟨z.val,z.property.1,e⟩)

variable [T2Space S] [T2Space X] [SecondCountableTopology S] [SecondCountableTopology X]
    [CompactSpace S] [ConnectedSpace S] [ConnectedSpace X]

/-- The relative deformation in the original ambient space preserves the
obstruction with the same base path and the same actual surface subgroup. -/
theorem Moves.pull_q (reg : Generic A) (v : S) {x : X} (b : Path x (f v))
    (fi : Function.Injective f) (gi : Function.Injective g) :
    q (m.pull A (𝓡 4) hf hg) v b fi gi (m.pull_generic A hf hg reg) =
      q A v b fi gi reg :=
  q_relEnds _ _ _ _ _ _ _ _ (m.pull_rel A (𝓡 4) hf hg)
end

section
open SmoothInterior
variable [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
    [T2Space X] [SecondCountableTopology X] [ConnectedSpace X]
    [T2Space S] [SecondCountableTopology S] [ConnectedSpace S] [CompactSpace S]
    {ι : Type*} [Finite ι] {T : ι → Type*} [∀ i,TopologicalSpace (T i)]
    [∀ i,ChartedSpace (Euc 2) (T i)] [∀ i,IsManifold (𝓡 2) ∞ (T i)]
    [∀ i,T2Space (T i)] [∀ i,SecondCountableTopology (T i)] [∀ i,CompactSpace (T i)]
    (s : ∀ i,C(T i,space (𝓡 4) X)) (es : ∀ i,InteriorEmbedding (𝓡 4) (s i))

include es in
/-- A track avoiding the *original prescribed* closed ball, with all endpoints,
clock, incidences, regularity and the full count preserved. The protected
family is arbitrary and only needs to contain the two endpoint images. -/
theorem move_generic (o : InteriorOrientation (𝓡 4) X)
    (e₀ : C(UnitDisk 4,space (𝓡 4) X)) (pos : PositiveInterior (𝓡 4) o e₀)
    (d₀ : Disjoint (range e₀) (⋃ i,range (s i)))
    (hf : range f ⊆ (SmoothInterior.inclusion (𝓡 4) X) '' (⋃ i,range (s i)))
    (hg : range g ⊆ (SmoothInterior.inclusion (𝓡 4) X) '' (⋃ i,range (s i)))
    (reg : Generic A) (fi : Function.Injective f) (gi : Function.Injective g) :
    ∃ (B : Track f g) (gb : Generic B),
      (∀ z,(B.map z).1 ∉ range ((SmoothInterior.inclusion (𝓡 4) X).comp e₀)) ∧
      RelEnds B A ∧ (∀ z,(B.map z).2 = (A.map z).2) ∧
      (∀ u v,B.map u = B.map v ↔ A.map u = A.map v) ∧
      (∀ t,IsImmersion (𝓡 2) (𝓡 4) ∞ (fun z => (A.map (z,t)).1) →
        IsImmersion (𝓡 2) (𝓡 4) ∞ (fun z => (B.map (z,t)).1)) ∧
      (∀ t,IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (fun z => (A.map (z,t)).1) →
        IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (fun z => (B.map (z,t)).1)) ∧
      totalCrossings B = totalCrossings A ∧
      ∀ (v : S) (x : X) (b : Path x (f v)),q B v b fi gi gb = q A v b fi gi reg := by
  let j := SmoothInterior.inclusion (𝓡 4) X
  let K := ⋃ i,range (s i)
  let a : S × I → X := fun z => (A.map z).1
  obtain ⟨op,c⟩ := surface_complement (𝓡 4) s es
  have hd : MDifferentiable (cyl 2) (𝓡 4) a :=
    (contMDiff_fst.comp reg.1).mdifferentiable (by simp)
  have ov : IsOpen (j '' Kᶜ) := (openEmbedding (𝓡 4) X).isOpenMap _ op
  obtain ⟨x,⟨y,hy,rfl⟩,off⟩ :=
    lower_dimensional_image (cyl 2) (n:=4) (by simp [Module.finrank_prod,Euc]) a hd
      _ ov (c.nonempty.image j)
  have oo : IsOpen (Kᶜ \ j ⁻¹' range a) :=
    op.sdiff ((isCompact_range hd.continuous).isClosed.preimage j.continuous)
  letI := euclidean (𝓡 4) X
  letI := manifold (𝓡 4) X
  letI : ChartedSpace (Euc 4) ((𝓡 4).interior X) := euclidean (𝓡 4) X
  letI : IsManifold (𝓡 4) ∞ ((𝓡 4).interior X) := manifold (𝓡 4) X
  obtain ⟨e₁,p₁,_,sub⟩ := positive_ball o oo (x:=y) ⟨hy,off⟩
  obtain ⟨Φ,m⟩ := lemma_7_2 (𝓡 4) s es o e₀ e₁ pos p₁ d₀
    (disjoint_left.mpr fun _ h => (sub h).1)
  have outside (z) : (A.map z).1 ∉ range (j.comp e₁) := by
    rintro ⟨u,hu⟩
    exact (sub (mem_range_self u)).2 ⟨z,hu.symm⟩
  exact ⟨m.pull A (𝓡 4) hf hg,m.pull_generic A hf hg reg,
    m.pull_avoids A (𝓡 4) hf hg outside,m.pull_rel A (𝓡 4) hf hg,fun _ => rfl,
    post_eq _ _ _ _,m.pull_immerses A (𝓡 4) hf hg,m.pull_embeds A (𝓡 4) hf hg,
    m.pull_total A (𝓡 4) hf hg,fun v _ b => m.pull_q A hf hg reg v b fi gi⟩
end
end SurfaceConcordance.Sum.Glue
